//! Calls in the text: what they pass, what they hand back and the names
//! their prototypes give.

mod abi;
pub(crate) mod arguments;
mod changed_arguments;
mod com;
mod escaped_slots;
mod escapes;
mod fastcall_imports;
mod guids;
mod library;
mod noise;
mod parameters;
mod protos;
mod pushed_ahead;
mod results;
mod slot_reads;
mod typelib;
mod variadic;
mod void_results;
