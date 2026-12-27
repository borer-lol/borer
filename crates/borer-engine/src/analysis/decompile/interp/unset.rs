//! Why an ISO run refused a read, by type.

/// What a read ISO C does not define was of.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Unset {
    /// A register the text never declares, by name.
    Register(String),
    /// A parameter the signature does not list, by position from one.
    Parameter(usize),
    /// A variable no line set before, by name.
    Variable(String),
    /// A byte of a local no line wrote before, by the address the byte has
    /// in the run.
    Local(u64),
}

impl std::fmt::Display for Unset {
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
