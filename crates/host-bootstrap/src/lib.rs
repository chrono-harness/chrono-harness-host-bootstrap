//! 本宿主的源码构建、共享启动和所有者升级；政策仍来自宿主登记。
#![allow(unexpected_cfgs)]

#[cfg(not(verus_keep_ghost))]
pub mod bindings;
#[cfg(not(verus_keep_ghost))]
pub mod cargo_proofs;
#[cfg(not(verus_keep_ghost))]
mod codec;
#[cfg(not(verus_keep_ghost))]
pub mod compiler;
#[cfg(not(verus_keep_ghost))]
pub mod construction;
#[cfg(not(verus_keep_ghost))]
mod descriptors;
#[cfg(not(verus_keep_ghost))]
pub mod download;
#[cfg(not(verus_keep_ghost))]
pub mod environment;
#[cfg(not(verus_keep_ghost))]
pub mod execution;
#[cfg(not(verus_keep_ghost))]
pub mod files;
#[cfg(not(verus_keep_ghost))]
pub mod lifecycle;
#[cfg(not(verus_keep_ghost))]
pub mod native_scratch;
#[cfg(not(verus_keep_ghost))]
pub mod original;
#[cfg(not(verus_keep_ghost))]
pub mod owner;
#[cfg(not(verus_keep_ghost))]
pub mod owner_proof;
#[cfg(not(verus_keep_ghost))]
pub mod profile;
#[cfg(not(verus_keep_ghost))]
pub mod proved_build;
#[cfg(not(verus_keep_ghost))]
mod registered_methods;
#[cfg(not(verus_keep_ghost))]
pub mod report_query;
#[cfg(not(verus_keep_ghost))]
mod retention;
#[cfg(not(verus_keep_ghost))]
pub mod shared;
#[cfg(not(verus_keep_ghost))]
pub mod source;
#[cfg(not(verus_keep_ghost))]
pub mod template;
pub mod verified_bindings;
#[cfg(not(verus_keep_ghost))]
pub mod verified_cargo;
