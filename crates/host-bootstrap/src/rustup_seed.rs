//! Publish a verified archive in Rustup's private downloads directory.
use vstd::prelude::*;

#[cfg(not(verus_keep_ghost))]
use std::{fs, io, path::Path};

verus! {
pub(crate) fn publish_seed<E, C, P>(
    linked: Result<(), (Option<i32>, E)>,
    cross_device: i32,
    copy: C,
    publish: P,
) -> (out: Result<(), E>)
    where C: FnOnce() -> Result<(), E>, P: FnOnce() -> Result<(), E>,
    requires match linked {
        Ok(()) => publish.requires(()),
        Err((errno, _)) => errno == Some(cross_device) ==> (
            copy.requires(()) && (copy.ensures((), Ok::<(), E>(())) ==> publish.requires(()))
        ),
    },
    ensures match linked {
        Ok(()) => publish.ensures((), out),
        Err((errno, error)) => if errno != Some(cross_device) {
            out == Err(error)
        } else {
            (out.is_err() && copy.ensures((), out))
                || (copy.ensures((), Ok::<(), E>(())) && publish.ensures((), out))
        },
    },
{
    if let Err((errno, error)) = linked {
        if errno != Some(cross_device) {
            return Err(error);
        }
        copy()?;
    }
    publish()
}
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 81bba42bc5f0c72ba65a18186477355c19a5a5fbff5bb5c234fced9dd8d71b79 Stage on the destination filesystem and supply the link observation, copy and rename to publish_seed.
pub(super) fn seed_archive(
    source: &Path,
    downloads: &Path,
    digest: &str,
    link: impl FnOnce(&Path, &Path) -> io::Result<()>,
) -> io::Result<()> {
    let temporary = tempfile::tempdir_in(downloads)?;
    let stage = temporary.path().join("archive");
    let linked = link(source, &stage).map_err(|error| (error.raw_os_error(), error));
    publish_seed(
        linked,
        libc::EXDEV,
        || fs::copy(source, &stage).map(|_| ()),
        || fs::rename(&stage, downloads.join(digest)),
    )
}
