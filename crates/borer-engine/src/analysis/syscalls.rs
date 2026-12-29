//! Syscall sites: where a Linux program enters the kernel by number.
//!
//! A static or stripped Linux binary imports nothing, so what it can do
//! shows only where it calls the kernel itself: `syscall` on x86-64 with
//! the number in `rax`, `int 0x80` with it in `eax` (the i386 entry, which
//! 64-bit code can use too), and `svc #0` with it in `x8` on arm64 and in
//! `r7` on ARM32. [`syscall_sites`] finds each such instruction inside a
//! discovered function of an ELF and reads the number its block sets before it
//! (`mov eax, N`, `xor eax, eax`, `push N; pop rax`, `movz w8, #N`,
//! `ldr r7, =N`); a number set in another block, or computed, is unresolved
//! rather than guessed. The names come from the Linux table of the entry
//! used. The capability map, a function's summary and its listing read the
//! sites the way they read imported calls.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use super::typelib::{self, Decl};
use super::{Analysis, BasicBlock, Function};
use crate::isa::Isa;
use crate::isa::a32::{self, DpKind, ItState, Op, Operand, Width};
use crate::isa::x86::{
    Decoder, DecoderOptions, Instruction, InstructionInfoFactory, Mnemonic, OpAccess, OpKind,
    Register,
};
use crate::program::{BinaryFormat, Program};

/// Most syscall sites read from one program.
pub(crate) const SITES_MAX: usize = 4096;

/// How a program enters the kernel, which says where the number is and
/// which table names it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Gate {
    /// x86-64 `syscall`: the number in `rax`, the x86-64 table.
    Syscall,
    /// `int 0x80`: the number in `eax`, the i386 table.
    Int80,
    /// arm64 `svc #0`: the number in `x8`, the generic table.
    Svc,
    /// ARM32 `svc #0`: the number in `r7`, the table of the embedded ABI.
    Eabi,
}

impl Gate {
    /// Names a number by this entry's table.
    ///
    /// # Arguments
    ///
    /// * `nr` - The syscall number.
    ///
    /// # Returns
    ///
    /// The name, or `None` for a number the table does not list.
    fn name(self, nr: u64) -> Option<&'static str> {
        match self {
            Gate::Syscall => linux_syscall_name(nr),
            Gate::Int80 => i386_syscall_name(nr),
            Gate::Svc => crate::emulate::a64::a64_syscall_name(nr),
            Gate::Eabi => arm_syscall_name(nr),
        }
    }
}

/// A system call the C library declares with a variable list, and what the
/// kernel's own function of that name reads.
///
/// The kernel's functions take no variable list (`SYSCALL_DEFINE3(open,
/// ...)`): each reads its own count of registers and never one past it,
/// and some calls read fewer, as one they are passed before the list says.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum VariadicCall {
    /// `fcntl(fd, cmd, arg)`.
    Fcntl,
    /// `ioctl(fd, cmd, arg)`.
    Ioctl,
    /// `open(filename, flags, mode)`.
    Open,
    /// `openat(dfd, filename, flags, mode)`.
    OpenAt,
    /// `prctl(option, arg2, arg3, arg4, arg5)`.
    Prctl,
}

impl VariadicCall {
    /// Returns the call a system call's name names, `None` for any other.
    ///
    /// # Arguments
    ///
    /// * `name` - The name, as the syscall tables give it.
    pub(crate) fn of(name: &str) -> Option<Self> {
        Some(match name {
            "fcntl" => Self::Fcntl,
            "ioctl" => Self::Ioctl,
            "open" => Self::Open,
            "openat" => Self::OpenAt,
            "prctl" => Self::Prctl,
            _ => return None,
        })
    }

    /// Returns how many arguments the kernel's function takes.
    pub(crate) const fn count(self) -> usize {
        match self {
            Self::Fcntl | Self::Ioctl | Self::Open => 3,
            Self::OpenAt => 4,
            Self::Prctl => 5,
        }
    }

    /// Tells whether the kernel reads the argument past those declared, by
    /// the last argument before it.
    ///
    /// An open reads a mode only to create a file, and an `fcntl` command
    /// says whether it takes an argument. What an `ioctl` or a `prctl` reads
    /// is its driver's or its option's own.
    ///
    /// # Arguments
    ///
    /// * `selector` - The flags or the command, `None` when not known.
    pub(crate) fn rest(self, selector: Option<u64>) -> Rest {
        /// `O_CREAT` and the bit of `O_TMPFILE` that is its own.
        const CREATES: u64 = 0x40 | 0x40_0000;
        /// `F_GETFD`, `F_GETFL`, `F_GETOWN`, `F_GETSIG`, `F_GETLEASE`,
        /// `F_GETPIPE_SZ` and `F_GET_SEALS`.
        const ASKS: [u64; 7] = [1, 3, 9, 11, 1025, 1032, 1034];
        /// The commands that take an argument.
        ///
        /// `F_DUPFD`, `F_SETFD`, `F_SETFL`, `F_GETLK`, `F_SETLK`,
        /// `F_SETLKW`, `F_SETOWN`, `F_SETSIG`, `F_SETOWN_EX`,
        /// `F_GETOWN_EX`, `F_OFD_GETLK`, `F_OFD_SETLK`, `F_OFD_SETLKW`,
        /// `F_SETLEASE`, `F_NOTIFY`, `F_DUPFD_CLOEXEC`, `F_SETPIPE_SZ` and
        /// `F_ADD_SEALS`.
        const TAKES: [u64; 18] = [
            0, 2, 4, 5, 6, 7, 8, 10, 15, 16, 36, 37, 38, 1024, 1026, 1030, 1031, 1033,
        ];
        match (self, selector) {
            (Self::Open | Self::OpenAt, Some(flags)) if flags & CREATES == 0 => Rest::Unread,
            (Self::Open | Self::OpenAt, Some(_)) => Rest::Read,
            (Self::Fcntl, Some(command)) if ASKS.contains(&command) => Rest::Unread,
            (Self::Fcntl, Some(command)) if TAKES.contains(&command) => Rest::Read,
            (Self::Fcntl | Self::Ioctl | Self::Prctl, _) | (Self::Open | Self::OpenAt, None) => {
                Rest::Unknown
            }
        }
    }
}

/// What the kernel does with the arguments a variable list may pass it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Rest {
    /// It reads them.
    Read,
    /// It leaves them unread.
    Unread,
    /// Nothing says.
    Unknown,
}

/// One place a program enters the Linux kernel.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SyscallSite {
    /// The `syscall`, `int 0x80` or `svc #0` instruction's address.
    pub at: u64,
    /// How it enters the kernel.
    pub gate: Gate,
    /// The number its block sets, `None` when the block does not set one.
    pub nr: Option<u64>,
    /// The number's name, `None` when there is no number or the table does
    /// not list it.
    pub name: Option<&'static str>,
}

impl SyscallSite {
    /// Makes a site of an entry into the kernel, its number named.
    ///
    /// # Arguments
    ///
    /// * `entry` - The entry.
    fn of((at, gate, nr): Entry) -> Self {
        Self {
            at,
            gate,
            nr,
            name: nr.and_then(|nr| gate.name(nr)),
        }
    }

    /// The site as listings tag it: `syscall socket`, `syscall 999` for a
    /// number the table does not list, `syscall ?` for one its block does
    /// not set.
    #[must_use]
    pub fn label(&self) -> String {
        match (self.name, self.nr) {
            (Some(name), _) => format!("syscall {name}"),
            (None, Some(nr)) => format!("syscall {nr}"),
            (None, None) => String::from("syscall ?"),
        }
    }
}

/// Returns the x86-64 Linux name of a syscall number.
///
/// The table holds the numbers a bootstrap reaches for: memory and
/// mapping, process and thread control, the tracing and identity probes,
/// files and descriptors, and the clock. Unlisted numbers are reported bare
/// rather than guessed. The numbers are those of
/// `arch/x86/entry/syscalls/syscall_64.tbl` in the Linux source.
///
/// # Arguments
///
/// * `nr` - The number in `rax` at the `syscall`.
///
/// # Returns
///
/// The name, or `None` for a number this table does not list.
#[must_use]
pub fn linux_syscall_name(nr: u64) -> Option<&'static str> {
    Some(match nr {
        0 => "read",
        1 => "write",
        2 => "open",
        3 => "close",
        4 => "stat",
        5 => "fstat",
        8 => "lseek",
        9 => "mmap",
        10 => "mprotect",
        11 => "munmap",
        12 => "brk",
        13 => "rt_sigaction",
        14 => "rt_sigprocmask",
        16 => "ioctl",
        17 => "pread64",
        21 => "access",
        22 => "pipe",
        23 => "select",
        24 => "sched_yield",
        25 => "mremap",
        28 => "madvise",
        32 => "dup",
        33 => "dup2",
        35 => "nanosleep",
        39 => "getpid",
        41 => "socket",
        42 => "connect",
        43 => "accept",
        44 => "sendto",
        45 => "recvfrom",
        49 => "bind",
        50 => "listen",
        56 => "clone",
        57 => "fork",
        58 => "vfork",
        59 => "execve",
        60 => "exit",
        61 => "wait4",
        62 => "kill",
        63 => "uname",
        72 => "fcntl",
        89 => "readlink",
        96 => "gettimeofday",
        101 => "ptrace",
        102 => "getuid",
        110 => "getppid",
        157 => "prctl",
        158 => "arch_prctl",
        186 => "gettid",
        200 => "tkill",
        202 => "futex",
        218 => "set_tid_address",
        228 => "clock_gettime",
        230 => "clock_nanosleep",
        231 => "exit_group",
        234 => "tgkill",
        257 => "openat",
        262 => "newfstatat",
        273 => "set_robust_list",
        302 => "prlimit64",
        318 => "getrandom",
        319 => "memfd_create",
        322 => "execveat",
        334 => "rseq",
        435 => "clone3",
        _ => return None,
    })
}

/// Returns the Linux name of a system call number that i386 and ARM32 share.
///
/// ARM32 took over the numbers i386 had, and the two went apart later.
///
/// # Arguments
///
/// * `nr` - The number.
///
/// # Returns
///
/// The name, or `None` for a number the two do not share.
fn shared_syscall_name(nr: u64) -> Option<&'static str> {
    Some(match nr {
        1 => "exit",
        2 => "fork",
        3 => "read",
        4 => "write",
        5 => "open",
        6 => "close",
        8 => "creat",
        10 => "unlink",
        11 => "execve",
        12 => "chdir",
        15 => "chmod",
        19 => "lseek",
        20 => "getpid",
        26 => "ptrace",
        33 => "access",
        37 => "kill",
        38 => "rename",
        39 => "mkdir",
        41 => "dup",
        42 => "pipe",
        45 => "brk",
        54 => "ioctl",
        55 => "fcntl",
        63 => "dup2",
        64 => "getppid",
        91 => "munmap",
        114 => "wait4",
        120 => "clone",
        122 => "uname",
        125 => "mprotect",
        162 => "nanosleep",
        172 => "prctl",
        190 => "vfork",
        192 => "mmap2",
        224 => "gettid",
        240 => "futex",
        _ => return None,
    })
}

/// Returns the i386 Linux name of an `int 0x80` syscall number.
///
/// The table holds the calls a static i386 binary reaches for: files and
/// descriptors, processes, memory, identity and the sockets, both the
/// multiplexed `socketcall` and the direct calls Linux 4.3 added.
///
/// # Arguments
///
/// * `nr` - The number in `eax` at the `int 0x80`.
///
/// # Returns
///
/// The name, or `None` for a number this table does not list.
#[must_use]
pub fn i386_syscall_name(nr: u64) -> Option<&'static str> {
    Some(match nr {
        7 => "waitpid",
        90 => "old_mmap",
        102 => "socketcall",
        252 => "exit_group",
        295 => "openat",
        355 => "getrandom",
        356 => "memfd_create",
        358 => "execveat",
        359 => "socket",
        361 => "bind",
        362 => "connect",
        363 => "listen",
        364 => "accept4",
        369 => "sendto",
        371 => "recvfrom",
        _ => return shared_syscall_name(nr),
    })
}

/// Returns the ARM32 Linux name of a system call number of the embedded ABI.
///
/// The table holds the calls the other tables name. The numbers are those of
/// `arch/arm/tools/syscall.tbl` in the Linux source.
///
/// # Arguments
///
/// * `nr` - The number in `r7` at the `svc`.
///
/// # Returns
///
/// The name, or `None` for a number this table does not list.
#[must_use]
pub fn arm_syscall_name(nr: u64) -> Option<&'static str> {
    Some(match nr {
        163 => "mremap",
        220 => "madvise",
        248 => "exit_group",
        281 => "socket",
        282 => "bind",
        283 => "connect",
        284 => "listen",
        285 => "accept",
        290 => "sendto",
        292 => "recvfrom",
        322 => "openat",
        366 => "accept4",
        384 => "getrandom",
        385 => "memfd_create",
        387 => "execveat",
        _ => return shared_syscall_name(nr),
    })
}

/// Returns the name and the C library's declaration of the system call an
/// instruction makes.
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `a` - Its functions.
/// * `va` - The instruction's address.
///
/// # Returns
///
/// `None` when no site is there, its number has no name, or the library
/// declares no function of that name.
pub(crate) fn declared_at(
    p: &Program,
    a: &Analysis,
    va: u64,
) -> Option<(&'static str, &'static Decl)> {
    let sites = syscall_sites(p, a);
    let k = sites.binary_search_by_key(&va, |s| s.at).ok()?;
    let name = sites.get(k)?.name?;
    Some((name, typelib::declared(name, BinaryFormat::Elf)?))
}

/// Returns how many registers a call reads that the C library's
/// declarations do not tell, `None` for any other.
///
/// The first i386 calls of more than five arguments take the address of a
/// block that holds them (`old_mmap(struct mmap_arg_struct *)`), and
/// `socketcall` takes which socket call it makes and the address of that
/// call's own. The C library declares no function of either name. Its
/// `syslog(priority, format, ...)` is another function than the kernel's
/// `syslog(type, buf, len)`, which it calls `klogctl`.
///
/// # Arguments
///
/// * `name` - The name, as the syscall tables give it.
pub(crate) fn undeclared_arguments(name: &str) -> Option<usize> {
    match name {
        "old_mmap" => Some(1),
        "socketcall" => Some(2),
        "syslog" => Some(3),
        _ => None,
    }
}

/// Finds an ELF's syscall sites, in address order, at most [`SITES_MAX`].
///
/// The executable sections are searched for the entries' encodings, and
/// an encoding counts only where it is an instruction of a discovered
/// function's block; the number is read from that block alone. Any other
/// format has none: a PE's `syscall` numbers are Windows', which change
/// with every build. Neither has an ELF that states another system, whose
/// numbers mean other calls (FreeBSD's 39 is `getppid`, i386 Linux's
/// `mkdir`), or an ARM image that opens with a vector table, whose `svc`
/// is its own kernel's. The triage says that they are left out.
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `a` - Its functions.
///
/// # Returns
///
/// The sites, kept with the analysis once found.
pub fn syscall_sites(p: &Program, a: &Analysis) -> Arc<Vec<SyscallSite>> {
    a.derived.get_or_build("syscall_sites", (), || {
        if p.calls_linux() {
            scan(p, a)
        } else {
            Vec::new()
        }
    })
}

/// Finds the syscall sites of one function, in address order, at most
/// [`SITES_MAX`].
///
/// Functions may share a block, or enter it at different places, and
/// [`syscall_sites`] reads each instruction in one of them only. So the
/// function's own blocks are read here: one that jumps past the `mov` that
/// sets the number for the others has a site without a number.
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `a` - Its functions.
/// * `f` - The function.
///
/// # Returns
///
/// The sites, kept with the analysis once found, and none where
/// [`syscall_sites`] has none in its blocks.
pub(crate) fn sites_of(p: &Program, a: &Analysis, f: &Function) -> Arc<Vec<SyscallSite>> {
    let known = syscall_sites(p, a);
    if known.is_empty() {
        return known;
    }
    a.derived.get_or_build("function_syscalls", f.entry, || {
        let Some(isa) = p.arch.isa() else {
            return Vec::new();
        };
        let holds_one = |b: &&BasicBlock| {
            let next = known.partition_point(|s| s.at < b.start);
            known.get(next).is_some_and(|s| s.at < b.end)
        };
        let read = f.blocks.iter().filter(holds_one);
        let read = read.flat_map(|b| entries(p, isa, b));
        let mut out: Vec<SyscallSite> = read.map(SyscallSite::of).collect();
        out.sort_by_key(|s| s.at);
        out.dedup_by_key(|s| s.at);
        out.truncate(SITES_MAX);
        out
    })
}

/// Counts the instructions [`syscall_sites`] leaves out because the ELF
/// states a system whose numbers are not Linux's, at most [`SITES_MAX`].
///
/// Only the encodings Linux enters by are searched for, and another system
/// may use others (NetBSD's arm64 `svc #nr`, Solaris' `int 0x91`), so the
/// count comes with what was counted.
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `a` - Its functions.
///
/// # Returns
///
/// The count and the encodings it is of; `None` when the ELF states no
/// other system, or its instruction set is not searched.
pub(crate) fn unnamed_sites(p: &Program, a: &Analysis) -> Option<(usize, &'static str)> {
    if !p.calls_another_system() {
        return None;
    }
    let searched = match p.arch.isa()? {
        Isa::A64 | Isa::A32 => "svc #0",
        Isa::X86 { bits: 64 } => "syscall or int 0x80",
        Isa::X86 { .. } => "int 0x80",
        Isa::Rv(_) => return None,
    };
    Some((scan(p, a).len(), searched))
}

/// One entry into the kernel in a block: the instruction's address, the
/// gate, and the number the block leaves there.
type Entry = (u64, Gate, Option<u64>);

/// Reads a block's entries into the kernel, at most [`SITES_MAX`].
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `isa` - Its instruction set.
/// * `block` - The block.
fn entries(p: &Program, isa: Isa, block: &BasicBlock) -> Vec<Entry> {
    match isa {
        Isa::A64 => svc_entries(p, block),
        Isa::A32 => eabi_entries(p, block),
        Isa::Rv(_) => Vec::new(),
        Isa::X86 { bits } => x86_entries(p, block, bits),
    }
}

/// Searches the executable sections for syscall sites ([`syscall_sites`]),
/// whatever system the image is for.
///
/// PERF: a block that holds the encodings is read once, whichever of them
/// are instructions, so the work is linear in the sections.
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `a` - Its functions.
fn scan(p: &Program, a: &Analysis) -> Vec<SyscallSite> {
    let mut out = Vec::new();
    let Some(isa) = p.arch.isa() else {
        return out;
    };
    let mut read = BTreeSet::new();
    'sections: for s in p.sections.iter().filter(|s| s.executable) {
        let Some(bytes) = p.section_bytes(s) else {
            continue;
        };
        for off in (0..bytes.len()).filter(|&off| encodes_entry(isa, bytes, off)) {
            let va = s.va.0.saturating_add(crate::num::from_usize(off));
            let Some((_, block)) = a.block_at(va) else {
                continue;
            };
            if !read.insert(block.start) {
                continue;
            }
            let own = entries(p, isa, block).into_iter().filter(|&(at, ..)| {
                a.block_at(at)
                    .is_some_and(|(_, own)| own.start == block.start)
            });
            out.extend(own.map(SyscallSite::of));
            if out.len() >= SITES_MAX {
                break 'sections;
            }
        }
    }
    out.sort_by_key(|s| s.at);
    out.dedup_by_key(|s| s.at);
    out.truncate(SITES_MAX);
    out
}

/// `svc #0` on arm64, little-endian.
const SVC0: [u8; 4] = [0x01, 0x00, 0x00, 0xd4];

/// Tells whether a section's bytes hold the encoding of an entry into the
/// kernel at an offset, whether or not an instruction starts there.
///
/// On ARM32 it is the byte `df` of a T32 `svc #0`, or the top byte of an A32
/// one, whose high half is the condition: every value but `f`.
///
/// # Arguments
///
/// * `isa` - The instruction set.
/// * `bytes` - The section.
/// * `off` - The offset.
fn encodes_entry(isa: Isa, bytes: &[u8], off: usize) -> bool {
    let Some(rest) = bytes.get(off..) else {
        return false;
    };
    match isa {
        Isa::A64 => off.is_multiple_of(SVC0.len()) && rest.starts_with(&SVC0),
        Isa::A32 => {
            off.is_multiple_of(2)
                && matches!(rest, [0x00, top, ..] if top & 0x0f == 0x0f && *top < 0xf0)
        }
        Isa::Rv(_) => false,
        Isa::X86 { bits } => {
            (bits == 64 && rest.starts_with(&[0x0f, 0x05])) || rest.starts_with(&[0xcd, 0x80])
        }
    }
}

/// Reads the entries into the kernel of an x86 block, each with the number
/// the block leaves in `eax`.
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `block` - The block.
/// * `bits` - Decoder bitness.
///
/// # Returns
///
/// The first [`SITES_MAX`] in address order.
fn x86_entries(p: &Program, block: &BasicBlock, bits: u32) -> Vec<Entry> {
    let mut out = Vec::new();
    let code = usize::try_from(block.end.saturating_sub(block.start))
        .ok()
        .and_then(|len| p.read_va_upto(block.start, len))
        .unwrap_or_default();
    let mut factory = InstructionInfoFactory::new();
    let (mut value, mut pushed) = (None, None);
    for i in &mut Decoder::with_ip(bits, code, block.start, DecoderOptions::NONE) {
        let gate = match i.mnemonic() {
            Mnemonic::Syscall if bits == 64 => Some(Gate::Syscall),
            Mnemonic::Int if i.try_immediate(0).ok() == Some(0x80) => Some(Gate::Int80),
            _ => None,
        };
        if let Some(gate) = gate {
            out.push((i.ip(), gate, value));
            if out.len() == SITES_MAX {
                break;
            }
        }
        (value, pushed) = eax_after(&i, value, pushed, &mut factory);
    }
    out
}

/// The constant `eax` holds after an instruction, and the immediate the
/// instruction pushed, for a `pop rax` after it.
///
/// A syscall leaves its result in `eax`, so the next one's number is
/// whatever is set after it.
///
/// # Arguments
///
/// * `i` - The instruction.
/// * `value` - What `eax` held before it.
/// * `pushed` - The immediate the instruction before it pushed.
/// * `factory` - Reads which registers it writes.
fn eax_after(
    i: &Instruction,
    value: Option<u64>,
    pushed: Option<u64>,
    factory: &mut InstructionInfoFactory,
) -> (Option<u64>, Option<u64>) {
    if matches!(i.mnemonic(), Mnemonic::Syscall | Mnemonic::Int) {
        return (None, None);
    }
    let push = pushed_constant(i);
    let writes = factory.info(i).used_registers().iter().any(|u| {
        u.register().full_register() == Register::RAX
            && matches!(
                u.access(),
                OpAccess::Write
                    | OpAccess::ReadWrite
                    | OpAccess::CondWrite
                    | OpAccess::ReadCondWrite
            )
    });
    if !writes {
        return (value, push);
    }
    let set = constant_set(i, pushed).filter(|(r, _)| *r == Register::RAX);
    (set.map(|(_, value)| value), push)
}

/// Returns the immediate a `push` pushes, `None` for any other instruction.
///
/// # Arguments
///
/// * `i` - The instruction.
pub(crate) fn pushed_constant(i: &Instruction) -> Option<u64> {
    (i.mnemonic() == Mnemonic::Push)
        .then(|| i.try_immediate(0).ok())
        .flatten()
}

/// Returns the register an instruction sets whole to a constant, by its
/// 64-bit name, and the constant.
///
/// # Arguments
///
/// * `i` - The instruction.
/// * `pushed` - The immediate the instruction before it pushed.
pub(crate) fn constant_set(i: &Instruction, pushed: Option<u64>) -> Option<(Register, u64)> {
    let into = Some(i.op0_register())
        .filter(|r| i.op0_kind() == OpKind::Register && (r.is_gpr32() || r.is_gpr64()))?;
    let value = match i.mnemonic() {
        Mnemonic::Mov => i.try_immediate(1).ok(),
        Mnemonic::Xor if i.op1_kind() == OpKind::Register && i.op1_register() == into => Some(0),
        Mnemonic::Pop => pushed,
        _ => None,
    };
    Some((into.full_register(), value?))
}

/// Reads the `svc #0` instructions of an arm64 block, each with the number
/// the block leaves in `x8`.
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `block` - The block.
///
/// # Returns
///
/// The first [`SITES_MAX`] in address order.
fn svc_entries(p: &Program, block: &BasicBlock) -> Vec<Entry> {
    /// The register the number is in, `x8`.
    const NUMBER: usize = 8;
    let mut out = Vec::new();
    let mut held = BTreeMap::new();
    let mut at = block.start;
    while at < block.end
        && out.len() < SITES_MAX
        && let Some(word) = p.read_va(at, 4).and_then(|b| crate::num::u32_le(b, 0))
    {
        if word.to_le_bytes() == SVC0 {
            out.push((at, Gate::Svc, held.get(&NUMBER).copied().flatten()));
        }
        super::a64::follow_constants(&mut held, &crate::isa::a64::decode(word, at));
        at = at.saturating_add(4);
    }
    out
}

/// Reads the `svc #0` instructions of an ARM32 block, each with the number
/// the block leaves in `r7`.
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `block` - The block.
///
/// # Returns
///
/// The first [`SITES_MAX`] in address order.
fn eabi_entries(p: &Program, block: &BasicBlock) -> Vec<Entry> {
    let mut out = Vec::new();
    let mut it = ItState::default();
    let mut nr = None;
    let mut at = block.start;
    while at < block.end
        && out.len() < SITES_MAX
        && let Some(i) = super::a32::decode(p, at, &mut it)
    {
        if matches!(i.op, Op::Svc { imm: 0 }) {
            out.push((at, Gate::Eabi, nr));
        }
        nr = number_after(p, &i, nr);
        at = i.next();
    }
    out
}

/// The constant `r7` holds after an ARM32 instruction, as a move of an
/// immediate or a load of a literal nothing writes sets it.
///
/// # Arguments
///
/// * `p` - The loaded image, for the literal.
/// * `i` - The instruction.
/// * `held` - What `r7` held before it.
pub(super) fn number_after(p: &Program, i: &a32::Insn, held: Option<u64>) -> Option<u64> {
    if !i.registers().writes.contains(&a32::SYSCALL_NUMBER) {
        return held;
    }
    let set = if let Op::Dp {
        kind: DpKind::Mov,
        src: Operand::Imm { value, .. },
        ..
    } = i.op
    {
        Some(value)
    } else if let Op::Movw { imm, .. } = i.op {
        Some(u32::from(imm))
    } else if let Op::Load {
        width: Width::Word, ..
    } = i.op
    {
        i.literal()
            .filter(|&at| p.section_at(at).is_some_and(|s| !s.writable))
            .and_then(|at| crate::num::u32_le(p.read_va(at, 4)?, 0))
    } else {
        None
    };
    set.filter(|_| !i.predicated()).map(u64::from)
}

/// Tells whether an ARM32 instruction that calls out ([`a32::Insn::calls_out`])
/// passes its first argument register: a firmware call always does, a
/// system call by what its number names.
///
/// # Arguments
///
/// * `p` - The loaded image.
/// * `i` - The instruction.
/// * `nr` - The constant in `r7` before it, when known.
///
/// # Returns
///
/// `None` when it names no call the C library declares, or a condition may
/// skip one that takes no argument.
pub(super) fn takes_argument(p: &Program, i: &a32::Insn, nr: Option<u64>) -> Option<bool> {
    if i.registers().takes(a32::Reg::R(0)) {
        return Some(true);
    }
    let nr = nr.filter(|_| p.calls_linux() && matches!(i.op, Op::Svc { imm: 0 }))?;
    let d = typelib::declared(Gate::Eabi.name(nr)?, BinaryFormat::Elf)?;
    let takes = !d.params.is_empty() || d.variadic;
    Some(takes).filter(|&takes| takes || !i.predicated())
}

#[cfg(test)]
#[expect(
    clippy::missing_panics_doc,
    reason = "assertions are the point of a test"
)]
mod tests {
    /// A syscall number the table lists is named; one it does not stays bare.
    #[test]
    fn linux_syscall_numbers_are_named_where_listed() {
        assert_eq!(super::linux_syscall_name(10), Some("mprotect"));
        assert_eq!(super::linux_syscall_name(101), Some("ptrace"));
        assert_eq!(super::linux_syscall_name(231), Some("exit_group"));
        assert_eq!(super::linux_syscall_name(999), None);
    }
}
