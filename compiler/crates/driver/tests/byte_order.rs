//! Run a Proverb program under a real big-endian ABI. C only supplies
//! the input and prints the bytes. Both u128 implementations must agree.
#[path = "common/workspace.rs"]
mod workspace;

use std::process::Command;
use workspace::Workspace;

const PROGRAM: &str = r#"
use foundation::mem::{IntoBytes, FromBytes, bytes_len};

#[repr(C)]
#[derive(IntoBytes)]
struct Pair {
    first: u16,
    second: u16,
}

// The C caller chooses the position, so all the bytes are observable.
pub extern fn octet(n: u32, pos: u32) -> u32 {
    let i = pos as usize;
    let number: [u8; 4] = n.transmute();
    let p = Pair { first: 0x1234, second: 0xabcd };
    let _n = bytes_len<Pair>(snap!(p));
    let _v = <[u8; 4] as FromBytes>::any(Pair::bytes(snap!(p)), _);
    let pair: [u8; 4] = p.transmute();
    let wide: u128 = 0x0102030405060708_090a0b0c0d0e0f10;
    let halves: [u8; 16] = wide.transmute();
    if i < 4 {
        number[i] as u32
    } else if i < 8 {
        pair[i - 4] as u32
    } else if i < 24 {
        halves[i - 8] as u32
    } else {
        0
    }
}
"#;

const PRINT: &str = r#"
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
extern uint32_t octet(uint32_t, uint32_t);
int main(void) {
    for (size_t i = 0; i < 24; ++i) {
        printf("%02x", (unsigned)octet(0x89abcdefu, i));
        if (i == 3 || i == 7 || i == 23) putchar('\n');
    }
    return 0;
}
"#;

fn run(cmd: &mut Command) -> String {
    let result = cmd.output().unwrap_or_else(|e| panic!("{cmd:?}: {e}"));
    assert!(
        result.status.success(),
        "{cmd:?}: {}\n{}",
        result.status,
        String::from_utf8_lossy(&result.stderr)
    );
    String::from_utf8(result.stdout).unwrap()
}

#[test]
#[ignore = "requires s390x-linux-gnu-gcc, static libc and qemu-s390x"]
fn numbers_and_fields_have_the_targets_byte_order() {
    let w = Workspace::new();
    w.write("order.prvb", PROGRAM);
    w.write("print.c", PRINT);
    run(&mut w.command(&[
        "build",
        "order.prvb",
        "--emit",
        "c",
        "--target",
        "s390x-unknown-linux-gnu",
        "--profile",
        "release",
        "-o",
        "order.c",
    ]));
    for portable in [false, true] {
        let mut cc = Command::new("s390x-linux-gnu-gcc");
        cc.current_dir(&w.0).args(["-std=c11", "-O2", "-static"]);
        if portable {
            cc.arg("-DPROVERB_FORCE_PORTABLE_INT128");
        }
        run(cc.args(["order.c", "print.c", "-o", "order"]));
        let out = run(Command::new("qemu-s390x").current_dir(&w.0).arg("./order"));
        assert_eq!(
            out, "89abcdef\n1234abcd\n0102030405060708090a0b0c0d0e0f10\n",
            "portable = {portable}"
        );
    }
}
