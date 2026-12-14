#[path = "common/source.rs"]
mod source;

#[test]
fn borrowed_text_preserves_utf8_byte_lengths() {
    let text = include_str!("borrowed_text.prvb");
    source::compare(text, "returns 42", false);
}
