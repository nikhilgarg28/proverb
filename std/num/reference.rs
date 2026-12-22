// Emit the oracle's integer type, radix, bytes, and either a value or error.
fn main() {
    macro_rules! cases {
        ($t:ty, $under:expr, $over:expr) => {{
            let literals = [
                ("", 10),
                ("+", 10),
                ("-", 10),
                ("-0", 10),
                ("+0", 10),
                ("0", 10),
                ("+11", 2),
                ("00", 8),
                ("0x1", 16),
                ("001", 10),
                ("1_", 10),
                (" 1", 10),
                ("1 ", 10),
                ("2", 2),
                ("Z", 36),
                ("aF", 16),
                ("-a", 11),
                ("++1", 10),
                ("+-0", 10),
                ("\0", 16),
                ("é", 36),
                (&<$t>::MAX.to_string(), 10),
                (&<$t>::MIN.to_string(), 10),
                ($under, 10),
                ($over, 10),
            ];
            for (input, radix) in literals {
                let result = <$t>::from_str_radix(input, radix);
                let expected = match result {
                    Ok(n) => n.to_string(),
                    Err(e) => format!("{:?}", e.kind()),
                };
                let nonzero = match std::num::NonZero::<$t>::from_str_radix(input, radix) {
                    Ok(n) => n.get().to_string(),
                    Err(e) => format!("{:?}", e.kind()),
                };
                println!(
                    "{} {radix} {:?} {expected} {nonzero}",
                    stringify!($t),
                    input.as_bytes()
                );
            }
        }};
    }
    macro_rules! widths {
        ($u:ty, $i:ty) => {{
            cases!($u, "-1", &increment(&<$u>::MAX.to_string()));
            cases!(
                $i,
                &format!("-{}", increment(&<$i>::MIN.to_string()[1..])),
                &increment(&<$i>::MAX.to_string())
            );
        }};
    }
    widths!(u8, i8);
    widths!(u16, i16);
    widths!(u32, i32);
    widths!(u64, i64);
    widths!(u128, i128);
    widths!(usize, isize);
}

// String arithmetic includes u128::MAX + 1.
fn increment(n: &str) -> String {
    let mut digits = n.as_bytes().to_vec();
    for d in digits.iter_mut().rev() {
        if *d != b'9' {
            *d += 1;
            return String::from_utf8(digits).unwrap();
        }
        *d = b'0';
    }
    format!("1{}", String::from_utf8(digits).unwrap())
}
