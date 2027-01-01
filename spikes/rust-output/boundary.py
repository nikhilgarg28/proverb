"""Can a C caller select the proof-taking function by publishing its name?"""
from trials import *
import shutil

root=WORK/"bounds"
if root.exists(): shutil.rmtree(root)
shutil.copytree(HERE/"tests/proof",root)
source=root/"src/lib.prvb"
write(source,source.read_text()+'''
pub extern fn pick(i: usize) -> u32 {
    let bytes = [42u8];
    match byte(&bytes[..], i) {
        Some(n) => n as u32,
        None => 999,
    }
}
''')
for emit,file in [("header","bounds.h"),("c","bounds.c")]:
    proverb("build",root,"--offline","--backend","c","--emit",emit,"-o",root/file)
header=(root/"bounds.h").read_text()
assert " pick(" in header and " at(" not in header and " byte(" not in header
print([l for l in header.splitlines() if "pick(" in l])
write(root/"host.c",'''#include "bounds.h"
int main(void) { return pick(0)!=42 || pick(1)!=999 || pick(SIZE_MAX)!=999; }
''')
run("cc","-std=c11","bounds.c","host.c","-o","host",cwd=root)
print("valid and invalid indices",run(root/"host").returncode)
write(source,source.read_text().replace("pub fn at(","pub extern fn at("))
p=proverb("build",root,"--offline","--backend","c","--emit","header","-o",root/"bad.h",ok=False)
assert p.returncode and not (root/"bad.h").exists()
print(brief(p.stdout).split("on by default")[-1][:620])
