using System.Reflection;
using System.Runtime.Loader;
using Microsoft.CodeAnalysis;

namespace Rustlyn.GenHost;

/// <summary>
/// Collectible AssemblyLoadContext that loads analyzer assemblies and their
/// non-host dependencies via LoadFromStream so no DLL on disk is ever locked.
/// </summary>
internal sealed class NonLockingAnalyzerLoadContext : AssemblyLoadContext
{
    private readonly AssemblyDependencyResolver _resolver;
    private readonly string _baseDir;

    public NonLockingAnalyzerLoadContext(string analyzerPath)
        : base(name: $"genhost:{Path.GetFileName(analyzerPath)}", isCollectible: true)
    {
        _resolver = new AssemblyDependencyResolver(analyzerPath);
        _baseDir = Path.GetDirectoryName(analyzerPath) ?? string.Empty;
    }

    public Assembly LoadNonLocking(string dllPath)
    {
        byte[] bytes = File.ReadAllBytes(dllPath);
        using var stream = new MemoryStream(bytes, writable: false);
        return LoadFromStream(stream);
    }

    protected override Assembly? Load(AssemblyName assemblyName)
    {
        string? name = assemblyName.Name;
        if (string.IsNullOrEmpty(name))
            return null;

        // Always share Roslyn & core host contract assemblies with the default context
        // so IIncrementalGenerator / ISourceGenerator / GeneratorAttribute match type identity.
        if (IsSharedHostAssembly(name))
            return null;

        // Share System.* assemblies that exist in the host's default context/runtime pack,
        // while still allowing sibling NuGet packages (e.g. System.CodeDom,
        // System.Composition.*, System.Text.Encoding.CodePages) to resolve locally.
        if (name.StartsWith("System.", StringComparison.OrdinalIgnoreCase))
        {
            try
            {
                return AssemblyLoadContext.Default.LoadFromAssemblyName(new AssemblyName(name));
            }
            catch (FileNotFoundException)
            {
                // Not in the host runtime pack; fall through to local resolution.
            }
        }

        // First try resolving via the analyzer's dependency graph (.deps.json).
        string? resolvedPath = _resolver.ResolveAssemblyToPath(assemblyName);
        if (resolvedPath is not null && File.Exists(resolvedPath))
        {
            return LoadNonLocking(resolvedPath);
        }

        // Next check sibling DLLs beside the analyzer assembly.
        if (!string.IsNullOrEmpty(_baseDir))
        {
            string sibling = Path.Combine(_baseDir, name + ".dll");
            if (File.Exists(sibling))
                return LoadNonLocking(sibling);
        }

        // Fall back to default context for any remaining runtime/framework assemblies.
        return null;
    }

    private static bool IsSharedHostAssembly(string name)
    {
        return name.Equals("Microsoft.CodeAnalysis", StringComparison.OrdinalIgnoreCase)
            || name.Equals("Microsoft.CodeAnalysis.CSharp", StringComparison.OrdinalIgnoreCase)
            || name.StartsWith("Microsoft.CodeAnalysis.", StringComparison.OrdinalIgnoreCase)
            || name.Equals("System.Collections.Immutable", StringComparison.OrdinalIgnoreCase)
            || name.Equals("System.Reflection.Metadata", StringComparison.OrdinalIgnoreCase)
            || name.Equals("netstandard", StringComparison.OrdinalIgnoreCase)
            || name.Equals("mscorlib", StringComparison.OrdinalIgnoreCase);
    }
}

/// <summary>
/// Loads only C# Source Generators (IIncrementalGenerator / ISourceGenerator) from
/// analyzer DLLs, skipping DiagnosticAnalyzers completely.
/// </summary>
internal static class AnalyzerLoader
{
    public sealed record LoadedGenerators(
        List<ISourceGenerator> Generators,
        List<NonLockingAnalyzerLoadContext> Contexts);

    /// <summary>
    /// Unity's generator of the list of an assembly's scripts, which Unity adds to every assembly.
    /// The editor reads the list from the built assembly, nothing in the code names it, and for a
    /// large project it is a file of tens of megabytes: it is not run here.
    /// </summary>
    private const string UnityScriptList = "Unity.MonoScriptGenerator.MonoScriptInfoGenerator";

    public static LoadedGenerators Load(IEnumerable<string> analyzerPaths, List<string> warnings)
    {
        var generators = new List<ISourceGenerator>();
        var contexts = new List<NonLockingAnalyzerLoadContext>();
        var seen = new HashSet<string>(
            OperatingSystem.IsWindows() ? StringComparer.OrdinalIgnoreCase : StringComparer.Ordinal);

        foreach (string rawPath in analyzerPaths)
        {
            if (string.IsNullOrWhiteSpace(rawPath))
                continue;

            string fullPath;
            try
            {
                fullPath = Path.GetFullPath(rawPath);
            }
            catch (Exception ex)
            {
                warnings.Add($"invalid analyzer path '{rawPath}': {ex.Message}");
                continue;
            }

            if (!seen.Add(fullPath) || !File.Exists(fullPath))
                continue;

            var context = new NonLockingAnalyzerLoadContext(fullPath);
            int addedFromAssembly = 0;

            try
            {
                Assembly assembly = context.LoadNonLocking(fullPath);
                Type?[] types;
                try
                {
                    types = assembly.GetTypes();
                }
                catch (ReflectionTypeLoadException rtle)
                {
                    types = rtle.Types;
                }

                foreach (Type? type in types)
                {
                    if (type is null || type.IsAbstract || type.IsInterface || type.ContainsGenericParameters)
                        continue;

                    if (!HasCSharpGeneratorAttribute(type) || type.FullName == UnityScriptList)
                        continue;

                    bool isIncremental = typeof(IIncrementalGenerator).IsAssignableFrom(type);
                    bool isSourceGen = typeof(ISourceGenerator).IsAssignableFrom(type);
                    if (!isIncremental && !isSourceGen)
                        continue;

                    if (type.GetConstructor(Type.EmptyTypes) is null)
                        continue;

                    try
                    {
                        object? instance = Activator.CreateInstance(type);
                        if (instance is IIncrementalGenerator inc)
                        {
                            generators.Add(inc.AsSourceGenerator());
                            addedFromAssembly++;
                        }
                        else if (instance is ISourceGenerator sg)
                        {
                            generators.Add(sg);
                            addedFromAssembly++;
                        }
                    }
                    catch (Exception ex)
                    {
                        warnings.Add($"failed to instantiate generator '{type.FullName}' from '{Path.GetFileName(fullPath)}': {ex.Message}");
                    }
                }
            }
            catch (Exception ex)
            {
                warnings.Add($"failed to load analyzer '{Path.GetFileName(fullPath)}': {ex.Message}");
            }

            if (addedFromAssembly > 0)
            {
                contexts.Add(context);
            }
            else
            {
                // No C# source generators in this DLL (e.g., DiagnosticAnalyzer-only DLL) -> unload immediately.
                context.Unload();
            }
        }

        return new LoadedGenerators(generators, contexts);
    }

    private static bool HasCSharpGeneratorAttribute(Type type)
    {
        foreach (object attr in type.GetCustomAttributes(inherit: false))
        {
            if (attr is GeneratorAttribute genAttr)
            {
                if (genAttr.Languages.Length == 0)
                    return true;
                foreach (string lang in genAttr.Languages)
                {
                    if (lang.Equals(LanguageNames.CSharp, StringComparison.OrdinalIgnoreCase))
                        return true;
                }
                return false;
            }
        }
        return false;
    }
}
