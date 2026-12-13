import mmap
import sys
from pathlib import Path

from emit import View

with (
    open(sys.argv[1], "rb") as fd,
    mmap.mmap(fd.fileno(), 0, access=mmap.ACCESS_READ) as m,
):
    v = View(m)
    print("#include <stdint.h>\n#include <stdio.h>\ntypedef uint32_t U;")
    for i in range(v.n):
        f = v.fn(i)
        for prefix in ["pv_f", "f"]:
            params = ",".join(["U"] * f.params) or "void"
            print(f"extern U {prefix}{i}({params});")
    print("int main(void){\nunsigned checks=0;")
    for i in range(v.n):
        f = v.fn(i)
        cases = (
            [()]
            if f.params == 0
            else [(j,) for j in [0, 1, 2, 3, 5]]
            if f.params == 1
            else [(0, 0), (1, 2), (2, 1), (3, 2), (2, 4)]
            if Path(sys.argv[1]).stem == "full750"
            else [(0, 0), (10000, 1), (0, 5000), (5, 17), (2**32 - 1, 2**31)]
        )
        for args in cases:
            call = str(i) + "(" + ",".join(str(a) + "u" for a in args) + ")"
            print(
                f'if(f{call}!=pv_f{call}){{printf("mismatch {call}\\n");return 1;}}++checks;'
            )
    print('printf("%u comparisons passed\\n",checks);return 0;}')
