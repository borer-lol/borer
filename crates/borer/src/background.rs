//! The analysis a load starts by itself, so the first request that reads
//! code finds it made or joins it running.

use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::{Arc, Mutex, OnceLock, Weak};
use std::thread::JoinHandle;

use borer_engine::analysis::Analysis;
use borer_engine::cancel::Cancel;
use borer_engine::pack::Packs;
use borer_engine::program::{Feature, Program};

use crate::BorerServer;
use crate::requests::say_on_stderr;
use crate::state::{lock, read_lock};

/// File size in bytes from which a load starts no analysis: one of such a
/// file waits for the first request that reads code.
const STARTS_BELOW: usize = 32 * 1024 * 1024;

/// Holders of a [`Started`]'s cell when no request waits for it: the
/// `Started` itself and its [`Job`].
const OWN_HOLDERS: usize = 2;

/// The analyses loads start: one thread computes them one at a time, and
/// only the newest load's waits for it.
#[derive(Debug, Default)]
pub(crate) struct Background {
    /// The loaded program's analysis, until a request publishes it or
    /// another load replaces the program.
    held: Option<Started>,
    /// The computation the thread takes when the one it runs has ended.
    next: Option<Job>,
    /// Whether the thread runs.
    running: bool,
}

impl Background {
    /// Lets go of the loaded program's analysis: one not begun never runs,
    /// and one running that no request waits for stops at the end of the
    /// phase running.
    pub(crate) fn clear(&mut self) {
        self.next = None;
        self.held = None;
    }

    /// Whether a computation runs, one that was cut included.
    pub(crate) fn is_running(&self) -> bool {
        self.running
    }

    /// Takes the computation waiting; with none, the thread asking ends.
    fn take_next(&mut self) -> Option<Job> {
        let next = self.next.take();
        self.running = next.is_some();
        next
    }
}

/// One analysis a load asked for.
///
/// Dropped, it stops the computation at the end of the phase running,
/// unless a request holds the cell too: that request gets its program's
/// analysis whole.
#[derive(Debug)]
struct Started {
    /// The cell the job fills and requests join through
    /// [`crate::state::PendingAnalysis`].
    cell: Arc<OnceLock<Arc<Analysis>>>,
    /// Stops the computation.
    cut: Cancel,
}

impl Drop for Started {
    /// Raises the flag when no request holds the cell.
    ///
    /// No request can take the cell after the count: a load drops this with
    /// the program write-locked and the pending link replaced, and requests
    /// take it under the program's read lock.
    fn drop(&mut self) {
        if Arc::strong_count(&self.cell) <= OWN_HOLDERS {
            self.cut.raise();
        }
    }
}

/// A computation with all it holds, its program included.
struct Job(Box<dyn FnOnce() + Send>);

impl std::fmt::Debug for Job {
    /// Names the type; the computation has nothing to show.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("Job")
    }
}

/// Runs the computations waiting, one after another, until none is left or
/// the server has ended.
///
/// Between two it holds nothing of either, and hands the memory the last
/// one freed back to the system. One that panics has been reported by the
/// panic hook and does not end the thread.
///
/// # Arguments
///
/// * `background` - The server's computations, not kept alive by the
///   thread, so a server that ends drops them.
fn run_jobs(background: &Weak<Mutex<Background>>) {
    while let Some(Job(job)) = background.upgrade().and_then(|b| lock(&b).take_next()) {
        drop(catch_unwind(AssertUnwindSafe(job)));
        borer_live::release_free_memory();
    }
}

impl BorerServer {
    /// Starts the analysis of the program just loaded, on a thread of its
    /// own, when the file is smaller than [`STARTS_BELOW`].
    ///
    /// The load never waits: while the analysis of a program loaded before
    /// still runs, cut or not, this one waits for the thread, and another
    /// load takes its place. A request does not wait for the thread: it
    /// computes an analysis not begun itself, in the same cell.
    ///
    /// The result is not published: only a request that reads code puts an
    /// analysis in the server's state, so no answer depends on whether this
    /// one has finished.
    ///
    /// # Arguments
    ///
    /// * `program` - The program the load installed.
    pub(crate) fn start_analysis(&self, program: &Arc<Program>) {
        drop(self.start_analysis_with(program, Analysis::try_compute_with));
    }

    /// Starts `compute` for `program` as [`Self::start_analysis`] does.
    ///
    /// A computation that panics leaves the cell empty, and the request that
    /// joins it then computes the analysis itself, as it does when no thread
    /// could be started. One that was cut fills the cell with an empty
    /// analysis nobody can reach ([`Started`]).
    ///
    /// # Arguments
    ///
    /// * `program` - The program the load installed.
    /// * `compute` - Makes the analysis; `None` when its flag was raised.
    ///
    /// # Returns
    ///
    /// The thread, when it was started for this computation; `None` when
    /// the computation waits for the thread already running, or there is
    /// none: the file is too large or has no code analysis, another load
    /// replaced the program, a request got there first, or the system gave
    /// no thread.
    fn start_analysis_with(
        &self,
        program: &Arc<Program>,
        compute: impl FnOnce(&Program, Arc<Packs>) -> Option<Analysis> + Send + 'static,
    ) -> Option<JoinHandle<()>> {
        if program.bytes.len() >= STARTS_BELOW || program.refuses(Feature::Discover).is_some() {
            return None;
        }
        {
            let loaded = read_lock(&self.program);
            if !loaded.as_ref().is_some_and(|now| Arc::ptr_eq(now, program)) {
                return None;
            }
            let mut pending = lock(&self.pending_analysis);
            if pending.strong_count() > 0 || read_lock(&self.analysis).is_some() {
                return None;
            }
            let cell = Arc::<OnceLock<Arc<Analysis>>>::default();
            let cut = Cancel::new();
            *pending = Arc::downgrade(&cell);
            let mut background = lock(&self.background);
            background.held = Some(Started {
                cell: Arc::clone(&cell),
                cut: cut.clone(),
            });
            let program = Arc::clone(program);
            let packs = Arc::clone(&read_lock(&self.program_packs));
            background.next = Some(Job(Box::new(move || {
                if !cut.is_raised() {
                    cell.get_or_init(|| {
                        Arc::new(cut.within(|| compute(&program, packs)).unwrap_or_default())
                    });
                }
            })));
            if std::mem::replace(&mut background.running, true) {
                return None;
            }
        }
        let background = Arc::downgrade(&self.background);
        let started = std::thread::Builder::new()
            .name("load-analysis".to_owned())
            .spawn(move || run_jobs(&background));
        match started {
            Ok(thread) => Some(thread),
            Err(e) => {
                let mut background = lock(&self.background);
                background.next = None;
                background.running = false;
                drop(background);
                say_on_stderr(&format!(
                    "borer: no thread to analyze the loaded file ahead: {e}; the first request that reads code analyzes it"
                ));
                None
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use std::sync::mpsc::{Receiver, Sender, TryRecvError, channel};
    use std::sync::{Arc, Weak};
    use std::thread::{JoinHandle, ScopedJoinHandle};
    use std::time::Duration;

    use borer_engine::analysis::Analysis;
    use borer_engine::cancel::Cancel;
    use borer_engine::pack::Packs;
    use borer_engine::program::{Arch, Program};

    use crate::BorerServer;
    use crate::state::{RawLoad, lock, read_lock};
    use crate::testing::{call, code_server, load_raw, raw_server, server_with};

    /// Longest a test waits for a computation before it fails.
    const PATIENCE: Duration = Duration::from_mins(1);

    /// The test's end of a computation it holds ([`held`]).
    struct Control {
        /// Hears that the computation began.
        began: Receiver<()>,
        /// Lets the computation finish, when sent to or dropped.
        go: Sender<()>,
        /// Hears that the computation ended, and whether it was cut.
        cut: Receiver<bool>,
    }

    /// Makes a computation that runs until the test lets it go or its flag
    /// is raised, and answers an analysis of no functions, which no real one
    /// of the test programs is.
    fn held() -> (
        Control,
        impl FnOnce(&Program, Arc<Packs>) -> Option<Analysis> + Send + 'static,
    ) {
        let (begin, began) = channel();
        let (go, going) = channel();
        let (end, cut) = channel();
        let work = move |_: &Program, _: Arc<Packs>| {
            begin.send(()).unwrap_or_default();
            while !Cancel::raised() && going.try_recv() == Err(TryRecvError::Empty) {
                std::thread::yield_now();
            }
            let stopped = Cancel::raised();
            end.send(stopped).unwrap_or_default();
            (!stopped).then(Analysis::default)
        };
        (Control { began, go, cut }, work)
    }

    /// Waits until a request holds the cell beside the server and its
    /// thread, or has ended without it.
    ///
    /// # Arguments
    ///
    /// * `server` - The server.
    /// * `request` - The request's thread.
    fn wait_joined<T>(server: &BorerServer, request: &ScopedJoinHandle<'_, T>) {
        while lock(&server.pending_analysis).strong_count() <= super::OWN_HOLDERS
            && !request.is_finished()
        {
            std::thread::yield_now();
        }
    }

    /// Puts a one-instruction program in place of the loaded one, as a load
    /// does.
    ///
    /// # Arguments
    ///
    /// * `server` - The server.
    fn load_over(server: &BorerServer) {
        let program = Program::raw(
            vec![0xc3],
            Arch::X86_64,
            0,
            Some(0x1000),
            vec![borer_engine::program::Section::mapped(
                ".text", 0x1000, 0, 1, false, true,
            )],
        );
        drop(server.install(
            Arc::new(program),
            Arc::default(),
            (false, None, RawLoad::default()),
        ));
    }

    /// A load starts the analysis, which stays unpublished until a request
    /// reads code; that request takes the one made and nothing holds it
    /// twice.
    ///
    /// # Panics
    ///
    /// When the load starts nothing, publishes it, or the request makes
    /// another.
    #[test]
    fn a_load_starts_the_analysis_the_first_request_takes() {
        let file =
            std::env::temp_dir().join(format!("borer-load-analysis-{}.bin", std::process::id()));
        std::fs::write(&file, [0xc3; 16]).expect("written");
        let server = BorerServer::default();
        let loaded = load_raw(&server, &file, "0x10000");
        std::fs::remove_file(&file).expect("cleans up");
        loaded.expect("the file loads");
        let cell = lock(&server.pending_analysis)
            .upgrade()
            .expect("the load starts the analysis");
        let made = Arc::clone(cell.wait());
        assert!(!made.functions.is_empty());
        assert!(read_lock(&server.analysis).is_none(), "published by itself");
        let asked = server.ensure_analysis().expect("analyzes");
        assert!(Arc::ptr_eq(&made, &asked));
        assert!(lock(&server.background).held.is_none(), "held twice");
    }

    /// Answers that read only the file are the same before the analysis a
    /// load started and after it.
    ///
    /// # Panics
    ///
    /// When an answer changes, or the analysis was not made.
    #[test]
    fn no_file_answer_tells_that_the_analysis_ran() {
        let server = raw_server();
        let answers = || {
            let symbols = call(
                borer_front::tools::symbols,
                &server,
                &crate::params::SymbolsParams::default(),
            );
            (server.session_text(), symbols.expect("lists"))
        };
        let before = answers();
        server
            .start_analysis_with(
                &server.loaded().expect("loaded"),
                Analysis::try_compute_with,
            )
            .expect("starts")
            .join()
            .expect("ends");
        let made = lock(&server.pending_analysis).upgrade();
        assert!(made.is_some_and(|cell| cell.get().is_some()));
        assert_eq!(answers(), before);
    }

    /// A session that never reads code holds one analysis and nothing else
    /// of the computation, and the next load frees it.
    ///
    /// # Panics
    ///
    /// When the thread leaves the program held, or the analysis outlives
    /// the load.
    #[test]
    fn an_analysis_nobody_asked_for_is_freed_by_the_next_load() {
        let server = raw_server();
        let program = server.loaded().expect("loaded");
        server
            .start_analysis_with(&program, Analysis::try_compute_with)
            .expect("starts")
            .join()
            .expect("ends");
        assert_eq!(Arc::strong_count(&program), 2, "the server's and this one");
        let cell = lock(&server.pending_analysis).clone();
        assert_eq!(cell.strong_count(), 1);
        let made = cell
            .upgrade()
            .and_then(|cell| cell.get().map(Arc::downgrade))
            .expect("made");
        assert_eq!(made.strong_count(), 1);
        load_over(&server);
        assert_eq!((cell.strong_count(), made.strong_count()), (0, 0));
    }

    /// A load stops the analysis running for the program it replaces and
    /// frees that program, and the new program answers with its own.
    ///
    /// # Panics
    ///
    /// When the old computation runs on, its program stays held, or its
    /// result reaches the new program.
    #[test]
    fn a_load_cuts_the_analysis_of_the_program_it_replaces() {
        let server = raw_server();
        let program = server.loaded().expect("loaded");
        let (control, work) = held();
        let thread = server.start_analysis_with(&program, work).expect("starts");
        control.began.recv_timeout(PATIENCE).expect("begins");
        let old = Arc::downgrade(&program);
        drop(program);
        load_over(&server);
        assert_eq!(control.cut.recv_timeout(PATIENCE), Ok(true));
        thread.join().expect("ends");
        assert_eq!(old.strong_count(), 0, "the old program is still held");
        let now = server.ensure_analysis().expect("analyzes");
        assert_eq!(now.functions.len(), 1);
    }

    /// Starts, for the loaded program, a computation that runs on past its
    /// flag, as the phase running does, until the test lets it go.
    ///
    /// # Arguments
    ///
    /// * `server` - The server.
    /// * `log` - Hears `first` as the computation ends.
    ///
    /// # Returns
    ///
    /// What hears that it began, what lets it go when dropped, its thread
    /// and its program.
    fn start_phase(
        server: &BorerServer,
        log: Sender<&'static str>,
    ) -> (
        Receiver<()>,
        Sender<()>,
        Option<JoinHandle<()>>,
        Weak<Program>,
    ) {
        let (begin, began) = channel();
        let (go, going) = channel::<()>();
        let (program, thread) = start_loaded(server, move |_: &Program, _: Arc<Packs>| {
            begin.send(()).unwrap_or_default();
            going.recv().unwrap_or_default();
            log.send("first").unwrap_or_default();
            None
        });
        (began, go, thread, program)
    }

    /// Starts a computation for the loaded program, as a load does.
    ///
    /// # Arguments
    ///
    /// * `server` - The server.
    /// * `compute` - The computation.
    ///
    /// # Returns
    ///
    /// The program, not held, and the thread when one was started.
    fn start_loaded(
        server: &BorerServer,
        compute: impl FnOnce(&Program, Arc<Packs>) -> Option<Analysis> + Send + 'static,
    ) -> (Weak<Program>, Option<JoinHandle<()>>) {
        server.loaded().map_or_default(|program| {
            let thread = server.start_analysis_with(&program, compute);
            (Arc::downgrade(&program), thread)
        })
    }

    /// Of three loads in a row, the second's program is never computed nor
    /// held, and the third's is computed on the same thread once the first's
    /// computation, cut, has ended.
    ///
    /// # Panics
    ///
    /// When a second thread starts, the second program is kept, or the
    /// computations are others.
    #[test]
    fn loads_in_a_row_compute_only_the_newest_after_the_cut_one() {
        let server = raw_server();
        let (log, logged) = channel();
        let (began, go, thread, first) = start_phase(&server, log.clone());
        began.recv_timeout(PATIENCE).expect("begins");
        load_over(&server);
        let said = log.clone();
        let (second, beside) = start_loaded(&server, move |_: &Program, _: Arc<Packs>| {
            said.send("second").unwrap_or_default();
            None
        });
        assert!(beside.is_none(), "a second thread runs");
        load_over(&server);
        assert_eq!(second.strong_count(), 0, "a program never computed is held");
        let (third, beside) = start_loaded(&server, move |_: &Program, _: Arc<Packs>| {
            log.send("third").unwrap_or_default();
            None
        });
        assert!(beside.is_none(), "a second thread runs");
        assert_eq!(
            third.strong_count(),
            2,
            "the server's and the waiting job's"
        );
        drop(go);
        thread.expect("starts").join().expect("ends");
        assert_eq!(logged.iter().collect::<Vec<_>>(), ["first", "third"]);
        assert_eq!((first.strong_count(), third.strong_count()), (0, 1));
        assert!(!lock(&server.background).is_running());
    }

    /// A request that comes while a cut computation still runs computes its
    /// program's analysis itself, and the one waiting for the thread never
    /// runs.
    ///
    /// # Panics
    ///
    /// When the request waits for the cut one, or the analysis is computed
    /// twice.
    #[test]
    fn a_request_does_not_wait_behind_a_cut_analysis() {
        let server = raw_server();
        let (log, logged) = channel();
        let (began, go, thread, _) = start_phase(&server, log.clone());
        began.recv_timeout(PATIENCE).expect("begins");
        load_over(&server);
        let (_, beside) = start_loaded(&server, move |_: &Program, _: Arc<Packs>| {
            log.send("second").unwrap_or_default();
            None
        });
        assert!(beside.is_none(), "a second thread runs");
        let (answer, answered) = channel();
        let functions = std::thread::scope(|s| {
            s.spawn(|| answer.send(server.ensure_analysis().map(|a| a.functions.len())));
            let functions = answered.recv_timeout(PATIENCE);
            drop(go);
            functions
        });
        thread.expect("starts").join().expect("ends");
        assert_eq!(functions, Ok(Ok(1)));
        assert_eq!(logged.iter().collect::<Vec<_>>(), ["first"]);
    }

    /// A request that comes while the analysis runs takes that one, and its
    /// own raised flag neither cuts the analysis nor is lost to it.
    ///
    /// # Panics
    ///
    /// When the request computes its own, cuts the shared one, or no longer
    /// sees its flag.
    #[test]
    fn a_request_joins_the_running_analysis_and_keeps_its_flag() {
        let server = raw_server();
        let program = server.loaded().expect("loaded");
        let (control, work) = held();
        let thread = server.start_analysis_with(&program, work).expect("starts");
        control.began.recv_timeout(PATIENCE).expect("begins");
        let flag = Cancel::new();
        flag.raise();
        let (joined, raised) = std::thread::scope(|s| {
            let request = s.spawn(|| flag.within(|| (server.ensure_analysis(), Cancel::raised())));
            wait_joined(&server, &request);
            drop(control.go);
            request.join().expect("answers")
        });
        assert_eq!(control.cut.recv_timeout(PATIENCE), Ok(false));
        thread.join().expect("ends");
        assert!(raised, "the request lost its own flag");
        let joined = joined.expect("analyzes");
        assert!(joined.functions.is_empty(), "a second one was computed");
        let kept = server.ensure_analysis().expect("analyzes");
        assert!(Arc::ptr_eq(&joined, &kept));
    }

    /// A load leaves the analysis running while a request waits for it, and
    /// does not keep it for the new program.
    ///
    /// # Panics
    ///
    /// When the waiting request's analysis is cut or lands on the new
    /// program.
    #[test]
    fn a_load_does_not_cut_an_analysis_a_request_waits_for() {
        let server = raw_server();
        let program = server.loaded().expect("loaded");
        let (control, work) = held();
        let thread = server.start_analysis_with(&program, work).expect("starts");
        control.began.recv_timeout(PATIENCE).expect("begins");
        let waited = std::thread::scope(|s| {
            let request = s.spawn(|| server.ensure_analysis());
            wait_joined(&server, &request);
            load_over(&server);
            drop(control.go);
            request.join().expect("answers")
        });
        assert_eq!(control.cut.recv_timeout(PATIENCE), Ok(false));
        thread.join().expect("ends");
        assert!(waited.expect("analyzes").functions.is_empty());
        assert!(
            read_lock(&server.analysis).is_none(),
            "kept for the new one"
        );
    }

    /// A computation that panics while a request waits for it leaves that
    /// request to compute the analysis itself.
    ///
    /// # Panics
    ///
    /// When the fault ends the thread uncaught, the request gets no whole
    /// analysis, or a later load starts nothing.
    #[test]
    fn a_request_computes_the_analysis_a_faulted_thread_left() {
        let server = raw_server();
        let program = server.loaded().expect("loaded");
        let (go, going) = channel::<()>();
        let thread = server
            .start_analysis_with(&program, move |_: &Program, _: Arc<Packs>| {
                let let_go = going.recv();
                panic!("a phase fell over: {let_go:?}")
            })
            .expect("starts");
        let asked = std::thread::scope(|s| {
            let request = s.spawn(|| server.ensure_analysis());
            wait_joined(&server, &request);
            drop(go);
            request.join().expect("answers")
        });
        thread.join().expect("outlives the fault");
        assert!(!asked.expect("analyzes").functions.is_empty());
        assert!(lock(&server.background).held.is_none());
        load_over(&server);
        let now = server.loaded().expect("loaded");
        let next = server.start_analysis_with(&now, |_: &Program, _: Arc<Packs>| None);
        next.expect("a later load starts again")
            .join()
            .expect("ends");
    }

    /// A server that ends stops the analysis its load started.
    ///
    /// # Panics
    ///
    /// When the computation runs on.
    #[test]
    fn a_server_that_ends_cuts_its_analysis() {
        let server = raw_server();
        let program = server.loaded().expect("loaded");
        let (control, work) = held();
        let thread = server.start_analysis_with(&program, work).expect("starts");
        control.began.recv_timeout(PATIENCE).expect("begins");
        drop(server);
        assert_eq!(control.cut.recv_timeout(PATIENCE), Ok(true));
        thread.join().expect("ends");
    }

    /// A file of 32 MiB starts no analysis at load, one a byte smaller does.
    ///
    /// # Panics
    ///
    /// When the limit is another.
    #[test]
    fn a_file_at_the_size_limit_waits_for_a_request() {
        for (len, starts) in [(33_554_431, true), (33_554_432, false)] {
            let server = server_with(Program::raw(
                vec![0; len],
                Arch::X86_64,
                0,
                None,
                Vec::new(),
            ));
            let program = server.loaded().expect("loaded");
            let thread = server.start_analysis_with(&program, |_: &Program, _: Arc<Packs>| None);
            assert_eq!(thread.is_some(), starts, "{len} bytes");
            assert_eq!(
                lock(&server.background).held.is_some(),
                starts,
                "{len} bytes"
            );
            if let Some(thread) = thread {
                thread.join().expect("ends");
            }
        }
    }

    /// Nothing starts for a program with no code analysis, one loaded over,
    /// or one a request already computes.
    ///
    /// # Panics
    ///
    /// When a computation starts.
    #[test]
    fn nothing_starts_where_no_request_would_take_it() {
        let none = |_: &Program, _: Arc<Packs>| None;
        let unknown = code_server(Arch::Unknown, &[0xc3]);
        let program = unknown.loaded().expect("loaded");
        assert!(unknown.start_analysis_with(&program, none).is_none());
        let server = raw_server();
        let old = server.loaded().expect("loaded");
        load_over(&server);
        assert!(server.start_analysis_with(&old, none).is_none());
        let computing = Arc::default();
        *lock(&server.pending_analysis) = Arc::downgrade(&computing);
        let now = server.loaded().expect("loaded");
        assert!(server.start_analysis_with(&now, none).is_none());
    }
}
