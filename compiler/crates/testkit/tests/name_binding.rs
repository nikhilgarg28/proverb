//! Source identities and scopes survive core lowering and both backends.
#[path = "common/source.rs"]
mod source;

#[test]
fn aliases_namespaces_and_private_helpers_execute_by_declaration_identity() {
    let source = r#"
// file: app/main.prvb
use geometry::{Point as P, offset as delta};
fn main() -> u32 needs(Abort) {
    let value = tail();
    fn helper() -> (n: u32) gives(@(n === 4)) { 4 }
    let unused = { 0 };
    fn tail() -> (n: u32) gives(@(n === 4)) { helper() }
    let p: P = P(value + delta());
    let again = p;
    again.x + p.x + first() + second()
}
// file: app/a.prvb
fn helper() -> (n: u32) gives(@(n === 10)) { 10 }
pub(mod) fn first() -> (n: u32) gives(@(n === 10)) { helper() }
// file: app/b.prvb
fn helper() -> (n: u32) gives(@(n === 20)) { 20 }
pub(mod) fn second() -> (n: u32) gives(@(n === 20)) { helper() }
// file: geometry/main.prvb
use std::marker::{Copy as Duplicable};
#[derive(Duplicable)]
pub struct Point { pub x: u32 }
pub fn Point(x: u32) -> (p: Point) gives(@(p.x === x)) { Point { x } }
pub fn offset() -> (n: u32) gives(@(n === 3)) { 3 }
"#;
    source::compare(source.trim_start(), "returns 44", false);
}
