//! Reads an index before computing an analysis for a one-shot command.
//! For callers with an analysis, [`Analysis::derived`] keeps the key and
//! the file read back across repeated queries.

use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, PoisonError};
use std::time::SystemTime;

use borer_engine::analysis::{Analysis, Overlay};
use borer_engine::pack::Packs;
use borer_engine::program::Program;

use super::key::require_cache_dir;
use super::{
    CACHE_MAX, CodeIndex, IndexKey, build, index_key, load_from, load_in, render_functions, save_in,
};

/// Returns the key the program's index is stored under ([`index_key`]),
/// worked out once per analysis.
///
/// The key hashes every byte of the program and renders its whole symbol
/// and section tables, which every `grep` paid for again, and a build for
/// a second time after the look for a file it could read.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `analysis` - Its analysis, whose packs are part of the key.
pub(super) fn key(program: &Program, analysis: &Analysis) -> IndexKey {
    *analysis
        .derived
        .get_or_build("index_key", (), || index_key(program, &analysis.packs))
}

/// A version of an index file: its length and modification time.
type Version = (u64, Option<SystemTime>);

/// The one index kept for a file: the version it was read at, and what
/// that version held.
type Slot = Mutex<Option<(Version, Option<Arc<CodeIndex>>)>>;

/// Returns the program's index stored in `dir`, read from the file once
/// per version of it.
///
/// Every `grep` read the whole file again, tens of megabytes for a DLL;
/// the file's length and modification time stand for its version, so an
/// index rewritten or removed since is read again or found missing. The
/// memo holds one slot per file, and a new version replaces the one read
/// before it, so a rebuilt index never leaves an older copy loaded.
///
/// # Arguments
///
/// * `dir` - The index directory.
/// * `program` - The loaded image.
/// * `analysis` - Its analysis, whose memo keeps the index.
///
/// # Returns
///
/// The index and its path, or `None` when the file is absent, unreadable
/// or holds another key.
pub(super) fn held(
    dir: &Path,
    program: &Program,
    analysis: &Analysis,
) -> Option<(Arc<CodeIndex>, PathBuf)> {
    let key = key(program, analysis);
    let path = dir.join(key.file_name());
    let slot: Arc<Slot> = analysis
        .derived
        .get_or_build("code_index", path.clone(), || Mutex::new(None));
    let mut slot = slot.lock().unwrap_or_else(PoisonError::into_inner);
    let Ok(Some(meta)) = borer_engine::program::checked_metadata(&path) else {
        *slot = None;
        return None;
    };
    let version = (meta.len(), meta.modified().ok());
    let index = match slot.as_ref() {
        Some((seen, index)) if *seen == version => index.clone(),
        _ => {
            let index = load_from(&path)
                .filter(|index| index.key == key)
                .map(Arc::new);
            *slot = Some((version, index.clone()));
            index
        }
    }?;
    Some((index, path))
}

/// Reads the cache before asking a one-shot command for an analysis.
///
/// # Arguments
///
/// * `program` - The loaded image.
/// * `packs` - Its fitted packs.
/// * `analyze` - Supplies the analysis of `program` using the same packs
///   allocation, only when no valid index is cached.
///
/// # Returns
///
/// The index, its path, and whether this call built it.
///
/// # Errors
///
/// When the cache is unavailable, the analysis used different packs,
/// the build was cut short or the file cannot be written.
pub fn load_or_analyze(
    program: &Program,
    packs: &Packs,
    analyze: impl FnOnce() -> Analysis,
) -> Result<(Arc<CodeIndex>, PathBuf, bool), String> {
    load_or_analyze_in(&require_cache_dir()?, program, packs, analyze)
}

/// Reads or builds an index in a particular directory.
///
/// The one-shot command can release discovery results and memoized work
/// before allocating any posting lists.
///
/// # Arguments
///
/// * `dir` - The index directory.
/// * `program` - The loaded image.
/// * `packs` - Its fitted packs.
/// * `analyze` - As in [`load_or_analyze`].
///
/// # Returns
///
/// The index, its path, and whether this call built it.
///
/// # Errors
///
/// As in [`load_or_analyze`].
fn load_or_analyze_in(
    dir: &Path,
    program: &Program,
    packs: &Packs,
    analyze: impl FnOnce() -> Analysis,
) -> Result<(Arc<CodeIndex>, PathBuf, bool), String> {
    let key = index_key(program, packs);
    if let Some((index, path)) = load_in(dir, key) {
        return Ok((Arc::new(index), path, false));
    }
    let analysis = analyze();
    if !std::ptr::eq(packs, analysis.packs.as_ref()) {
        return Err("cannot index an analysis made with different packs".to_owned());
    }
    let functions = render_functions(program, &analysis, &Overlay::default());
    drop(analysis);
    save_in(dir, CodeIndex::new(key, functions), CACHE_MAX)
}

/// Reads the index for `program` from `dir`, or builds and stores it there
/// when none holds this program, borer build and set of packs.
///
/// # Arguments
///
/// * `dir` - The index directory.
/// * `program` - The loaded image.
/// * `analysis` - Its analysis.
/// * `cap` - Most bytes the directory keeps after a build.
///
/// # Returns
///
/// The index, its path, and whether it was built by this call.
///
/// # Errors
///
/// When the index had to be built and the file cannot be written, or the
/// request's deadline passed while it was built: a partial index is never
/// stored ([`borer_engine::cancel::Cancel::whole`]).
pub(super) fn load_or_build_in(
    dir: &Path,
    program: &Program,
    analysis: &Analysis,
    cap: u64,
) -> Result<(Arc<CodeIndex>, PathBuf, bool), String> {
    if let Some((index, path)) = held(dir, program, analysis) {
        return Ok((index, path, false));
    }
    let built = build(program, analysis, &Overlay::default());
    save_in(dir, built, cap)
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use borer_engine::analysis::{Analysis, Overlay};
    use borer_engine::cancel::Cancel;
    use borer_engine::program::{Arch, Program, Section, checked_metadata};

    use super::{held, load_or_analyze_in};
    use crate::index::tests::scratch;
    use crate::index::{IndexedFunction, build, save_to};

    /// The one-shot analysis goes away before the final cancellation check.
    ///
    /// # Panics
    ///
    /// When the cache is written while the analysis is still live.
    #[test]
    fn one_shot_analysis_is_released_before_saving() {
        /// Signals when the analysis releases its memoized results.
        struct OnRelease(Cancel);

        impl Drop for OnRelease {
            /// Cancels the request as the memo is freed.
            fn drop(&mut self) {
                self.0.raise();
            }
        }

        let dir = scratch("index_release");
        let program = Program::raw(Vec::new(), Arch::X86_64, 0, None, Vec::new());
        let analysis = Analysis::default();
        let packs = Arc::clone(&analysis.packs);
        let cancel = Cancel::new();
        analysis
            .derived
            .get_or_build("release", (), || OnRelease(cancel.clone()));
        let cut = cancel.within(|| load_or_analyze_in(&dir, &program, &packs, || analysis));
        assert!(cut.is_err() && cancel.is_raised());
        let target = dir.join(super::index_key(&program, &packs).file_name());
        assert!(matches!(checked_metadata(&target), Ok(None)));
        std::fs::remove_dir_all(&dir).expect("cleans up");
    }

    /// Only a complete index under the requested key avoids analysis.
    ///
    /// # Panics
    ///
    /// When a cancelled build writes a file or prevents a clean retry,
    /// a hit requests analysis, a miss stores the wrong packs, or a
    /// truncated or misplaced index does not rebuild to the same contents.
    #[test]
    fn only_a_valid_cached_index_skips_analysis() {
        let dir = scratch("index_before_analysis");
        let text = Section::mapped(".text", 0x1000, 0, 1, false, true);
        let program = Program::raw(vec![0xc3], Arch::X86_64, 0, Some(0x1000), vec![text]);
        let packs = Arc::default();
        let analyze = || Analysis::compute_with(&program, Arc::clone(&packs));
        let cancel = Cancel::new();
        cancel.raise();
        let cut = cancel.within(|| load_or_analyze_in(&dir, &program, &packs, analyze));
        assert!(cut.is_err());
        let target = dir.join(super::index_key(&program, &packs).file_name());
        assert!(matches!(checked_metadata(&target), Ok(None)));

        let load = || load_or_analyze_in(&dir, &program, &packs, analyze).expect("loads");
        let (first, path, built) = load();
        assert_eq!(path, target);
        assert!(built && !first.functions.is_empty());
        assert_eq!(first.functions.capacity(), first.functions.len());
        assert_eq!(*first, build(&program, &analyze(), &Overlay::default()));
        let hit = load_or_analyze_in(&dir, &program, &packs, || panic!("analyzed a cache hit"));
        assert_eq!(
            hit.expect("reads"),
            (Arc::clone(&first), path.clone(), false)
        );

        std::fs::write(&path, b"BORERIDX").expect("truncates");
        assert!(load_or_analyze_in(&dir, &program, &packs, Analysis::default).is_err());
        assert_eq!(load(), (Arc::clone(&first), path.clone(), true));

        let mut misplaced = first.as_ref().clone();
        misplaced.key.engine ^= 1;
        save_to(&misplaced, &path).expect("stores a different key");
        assert_eq!(load(), (first, path, true));
        std::fs::remove_dir_all(&dir).expect("cleans up");
    }

    /// A file is read once per version, and a rewritten file replaces the
    /// copy read before it rather than joining it; a removed file is found
    /// missing and lets its copy go.
    ///
    /// # Panics
    ///
    /// When the build's key is not kept, a read of an unchanged file reads
    /// it again, a rewrite is not seen, an older copy stays held, or a
    /// removed file is still found.
    #[test]
    fn a_rewritten_index_replaces_the_copy_held() {
        let dir = std::env::temp_dir().join(format!("borer_memo_{}", std::process::id()));
        std::fs::create_dir_all(&dir).expect("creates");
        let text = Section::mapped(".text", 0x1000, 0, 0x10, false, true);
        let program = Program::raw(vec![0xc3; 0x10], Arch::X86_64, 0, Some(0x1000), vec![text]);
        let analysis = Analysis::default();
        let index = build(&program, &analysis, &Overlay::default());
        let keys = analysis.derived.held("index_key");
        assert_eq!(keys, 1, "a build keeps the key it worked out");
        let path = dir.join(index.key.file_name());
        save_to(&index, &path).expect("writes");

        let (first, at) = held(&dir, &program, &analysis).expect("reads");
        assert_eq!(at, path);
        let (again, _) = held(&dir, &program, &analysis).expect("reads");
        assert!(
            Arc::ptr_eq(&first, &again),
            "an unchanged file is read once"
        );
        drop(again);

        let mut other = index;
        other.functions.push(IndexedFunction {
            entry: 0x1000,
            name: "longer".to_owned(),
            text: "return;\n".to_owned(),
        });
        save_to(&other, &path).expect("rewrites");
        let (second, _) = held(&dir, &program, &analysis).expect("reads the rewrite");
        assert_eq!(*second, other);
        assert_eq!(Arc::strong_count(&first), 1, "the older copy is let go");

        std::fs::remove_file(&path).expect("removes");
        assert!(held(&dir, &program, &analysis).is_none());
        assert_eq!(
            Arc::strong_count(&second),
            1,
            "a removed file's copy is let go"
        );
        std::fs::remove_dir_all(&dir).expect("cleans up");
    }
}
