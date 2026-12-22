// Exhaustive byte and byte-pair oracle. Keep the order in sync with parity.prvb.in.
fn main() {
    let mut hash = 0u32;
    let mut feed = |v: u8| hash = hash.wrapping_mul(16777619) ^ u32::from(v);
    for b in 0..=255u8 {
        for test in [
            b.is_ascii(),
            b.is_ascii_uppercase(),
            b.is_ascii_lowercase(),
            b.is_ascii_alphabetic(),
            b.is_ascii_digit(),
            b.is_ascii_alphanumeric(),
            b.is_ascii_hexdigit(),
            b.is_ascii_whitespace(),
            b.is_ascii_control(),
            b.is_ascii_graphic(),
            b.is_ascii_punctuation(),
        ] {
            feed(u8::from(test));
        }
        feed(b.to_ascii_lowercase());
        feed(b.to_ascii_uppercase());
        feed((b as char).to_digit(36).unwrap_or(255) as u8);
        for byte in std::ascii::escape_default(b) {
            feed(byte);
        }
        for other in 0..=255u8 {
            feed(u8::from(b.eq_ignore_ascii_case(&other)));
        }
    }
    println!("{hash}");
}
