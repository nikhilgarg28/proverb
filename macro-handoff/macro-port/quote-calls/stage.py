from pathlib import Path
import sys,os,argparse,tempfile
here=Path(__file__).resolve().parent
__file__=str(here.parent/'trait-loop/release_probe.py')
probe=Path(__file__).read_text()
exec(probe[:probe.index('def cold(')])
def steps(n):
    extra=''.join(f'fn spare_{i}() -> u32 {{ {i}u32 }}\n' for i in range(n))
    src=(here/'methods.prvb').read_text()+'''use std::logical::PartialEquiv;
#[derive(Model(derive(PartialEquiv)), PartialEq)]
pub struct Row { n: u32, flag: bool }
fn score() -> u32 {
    let a = A {};
    let b = B { n: 0u32 };
    let x = Row { n: a.fixed(), flag: true };
    let y = Row { n: b.fixed(), flag: true };
    if x == y && read(&a, &b) { a.fixed() } else { 37u32 }
}
#[test] fn report() -> Result<(),u32> { Err(score()) }
'''+extra
    if a.fields:
        proof=src.replace('fixed(&self) -> u32','fixed(&self) -> (r: u32) gives(@(r === 42u32))')
        proof='logic fn wrong() -> @(43u32 === 43u32) { _ }\nlogic fn token() -> @(42u32 === 42u32) { _ }\n'+proof.replace('42u32 } }','42u32 # (token()) } }')
        yield 'proof',proof,42
        yield 'invalid',proof.replace('42u32 #','43u32 #'),'P0312'
        yield 'repair',proof,42
        yield 'changed-proof',proof.replace('# (token())','# (wrong())'),'P0312'
        yield 'repair-proof',proof,42
        moved=proof.replace('42u32 # (token())',' 42u32 # (wrong())')
        yield 'moved',moved,'P0312'
        yield 'repaired',proof,42
        return
    src='fn helper(n: u32) -> u32 { n }\n'+src.replace('42u32 } }','helper(42u32) } }')
    fixed=src.replace('helper(42u32)','helper(43u32)')
    other=fixed.replace('11u32 } }','12u32 } }')
    yield 'initial',src,42
    yield 'fixed',fixed,43
    yield 'computed',other,37
    yield 'undo',fixed,43
    yield 'repair',src,42
    yield 'wider',src.replace('helper(42u32)','helper(123u32)'),123
    yield 'restore',src,42
cold_source=probe[probe.index('def cold('):probe.index('parser=argparse.')]
exec(cold_source[:cold_source.index('    code=code')] + """
    code=code.replace('#[test] fn report() -> Result<(),u32> { Err(score()) }','fn main() -> u32 { score() }')
""" + cold_source[cold_source.index("    (root/'src').mkdir()"):])
exec(probe[probe.index('parser=argparse.'):])
