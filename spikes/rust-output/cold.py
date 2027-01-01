"""Emit first. Does a link input exist before building an executable?"""
from c_matrix import *

def cold():
    for form in ("standalone.c","modules"):
        d=WORK/"cold"/form.replace(".c","")
        if d.exists(): shutil.rmtree(d)
        setup("rust",d)
        proverb("build",d/"pkg","--offline","--backend","c","--emit","c","-o",d/form)
        print(form, [str(p.relative_to(d)) for p in d.rglob("libproverb_rust_shim.a")])
    p=proverb("check",d/"pkg","--offline","--target","thumbv7em-none-eabi",ok=False)
    print(p.returncode,brief(p.stdout)[-530:])

if __name__=="__main__": cold()
