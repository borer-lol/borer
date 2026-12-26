//! What a run refused because ISO C does not define it, by type.

/// What ISO C does not define: a read of something nothing set, or a shift.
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
    /// A shift by a negative count, or by the width of its type or more.
    Shift {
        /// The count, as its own type reads it.
        by: i128,
        /// The width of the shifted value's promoted type, in bits.
        bits: u8,
    },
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
            Self::Shift { by, bits } => {
                write!(f, "a shift by {by} of a {bits} bit value is undefined")
            }
        }
    }
}
