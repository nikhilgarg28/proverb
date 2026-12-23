#[path = "common/source.rs"]
mod source;

#[test]
fn characters_preserve_scalar_values_in_all_backends() {
    let text = r#"
fn checked(n: u32) -> char needs(@(n < 0xD800)) { char::from(n) }
fn code(c: char) -> (r: u32) gives(@(r <= 0x10FFFF)) { c as u32 }
fn roundtrip(c: char) -> char { char::from(c as u32) }
fn main() -> u32 needs(Abort) {
    assert(checked(65) == 'A');
    assert(roundtrip('\u{10_FFFF}') == '\u{10_FFFF}');
    assert(code('😀') == 0x1F600);
    assert('\n' as u32 == 10);
    assert(b'\xFF' == 255u8);
    assert('a' < 'é');
    char::from(42) as u32
}
"#;
    source::compare(text, "returns 42", false);
}
