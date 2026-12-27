//! Why a run of the text ends, by type and in words.

use crate::emulate::Stop;

/// Why a run of the text ended.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum End {
    /// A `return`, with its value at the return type's width, `None` for a
    /// function that returns nothing.
    Returned(Option<u64>),
    /// The text ends the path: a trap, or a jump through a pointer.
    Trap,
    /// A read or a write of memory nothing backs.
    Fault(u64),
    /// The step budget ran out.
    Budget,
    /// A callee did not return: its name and how it stopped.
    Callee(String, Stop),
    /// Something this reader does not run.
    Unchecked(String),
    /// What ISO C does not define, read in [`Mode::Iso`](super::Mode::Iso):
    /// a read of what nothing set.
    Refused(Undefined),
}

impl std::fmt::Display for End {
    /// Writes what the run did, as `returns 0x1`.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Returned(Some(value)) => write!(f, "returns {value:#x}"),
            Self::Returned(None) => f.write_str("returns void"),
            Self::Trap => f.write_str("stops at a trap or a jump through a pointer"),
            Self::Fault(at) => write!(f, "stops at {at:#x}, which nothing maps"),
            Self::Budget => f.write_str("runs out of steps"),
            Self::Callee(name, stop) => write!(f, "stops in a call to {name} ({stop})"),
            Self::Unchecked(why) => write!(f, "stops unchecked ({why})"),
            Self::Refused(why) => write!(f, "stops as ISO C ({why})"),
        }
    }
}

/// A read of something nothing set, which ISO C does not define.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Undefined {
    /// A read of a register the text never declares, by name.
    Register(String),
    /// A read of a parameter the signature does not list, by position from
    /// one.
    Parameter(usize),
    /// A read of a variable no line set before, by name.
    Variable(String),
    /// A read of a byte of a local no line wrote before, by the address the
    /// byte has in the run.
    Local(u64),
}

impl std::fmt::Display for Undefined {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Register(name) => {
                write!(
                    f,
                    "`{name}` is read, and the text never declares or sets it"
                )
            }
            Self::Parameter(n) => {
                write!(f, "`a{n}` is read, and the signature does not list it")
            }
            Self::Variable(name) => write!(f, "`{name}` is read before any line sets it"),
            Self::Local(at) => {
                write!(
                    f,
                    "a byte of a local at {at:#x} is read before any line writes it"
                )
            }
        }
    }
}
