#[path = "common/source.rs"]
mod source;

#[test]
fn floats_preserve_all_bits_across_backends() {
    let text = include_str!("float_bits.prvb");
    source::compare(text, "returns 42", false);
}
