//! Out-of-process Roslyn Source Generator host (`rustlyn-genhost`) discovery
//! and supervision.

pub mod supervisor;

pub use supervisor::{
    DEFAULT_IDLE_TIMEOUT, GenHostClient, GenHostHandle, GenHostLaunch, GenHostResponse,
    discover_genhost_binary,
};
