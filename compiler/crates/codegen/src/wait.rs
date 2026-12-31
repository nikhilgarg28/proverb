//! How a thread sleeps at an address and how others wake it, as the native
//! backends ask the system for it. The C backend writes the same calls in C.
use crate::c_call::Convention;
use Arg::{At, Number, Old};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step {
    /// Sleep for as long as the word holds this value, without a time limit.
    Wait,
    Wake {
        all: bool,
    },
}

/// An argument. Each fills a whole register: a callee that takes 32 bits reads
/// no more than those.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Arg {
    /// The address of the word.
    At,
    /// The value that a wait expects there.
    Old,
    Number(u32),
}

/// A call of a function of the C library, whose result says nothing that a
/// wait or a wake needs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Call {
    pub function: &'static str,
    /// Whether its arguments after the first are variadic.
    pub variadic: bool,
    pub args: Vec<Arg>,
}

/// The call for a step on this platform. One function always takes the same
/// number of arguments.
pub fn call(on: Convention, step: Step) -> Call {
    // Linux gives a system call another number on each architecture.
    let futex = match on {
        Convention::X86_64 => 202,
        Convention::Arm64 => 98,
        Convention::AppleArm64 => {
            let (function, args) = match step {
                // UL_COMPARE_AND_WAIT
                Step::Wait => ("__ulock_wait", vec![Number(1), At, Old, Number(0)]),
                Step::Wake { all: false } => ("__ulock_wake", vec![Number(1), At, Number(0)]),
                // .. | ULF_WAKE_ALL
                Step::Wake { all: true } => ("__ulock_wake", vec![Number(0x101), At, Number(0)]),
            };
            return Call {
                function,
                variadic: false,
                args,
            };
        }
    };
    // FUTEX_WAIT_PRIVATE and FUTEX_WAKE_PRIVATE
    let (operation, value) = match step {
        Step::Wait => (128, Old),
        Step::Wake { all: false } => (129, Number(1)),
        Step::Wake { all: true } => (129, Number(i32::MAX as u32)),
    };
    Call {
        function: "syscall",
        variadic: true,
        args: vec![Number(futex), At, Number(operation), value, Number(0)],
    }
}

/// On Linux the number is the one that the system's own headers give.
#[cfg(all(test, target_os = "linux"))]
#[test]
fn linux_knows_the_number() {
    let host = Convention::host().unwrap();
    let number = u32::try_from(libc::SYS_futex).unwrap();
    assert_eq!(call(host, Step::Wait).args[0], Number(number));
}
