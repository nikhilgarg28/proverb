p='/tmp/gen49/pr.md'
s=open(p).read()
def r(a,b,n=1):
    global s
    assert s.count(a)==n,(a,s.count(a)); s=s.replace(a,b)
r("(13 rules), with 107 examples","(14 rules), with 113 examples")
r("- The 107 examples are paper examples.","- The 113 examples are paper examples.")
r("1065 rules, 2552 examples","1066 rules, 2552 examples")
r("- `Iterator` and the closure traits state what they borrow with `&mut` in a second associated type.\n",
  "- `Iterator` and the closure traits state what they borrow with `&mut` in a second associated type.\n- `Allocator` has both types too, so an allocator may name what it needs itself, such as an arena that it shares or `Suspend`. A function that is generic over allocators lists these two as well.\n")
r("All are answered in the issue. No fresh reader has seen the answers to the last 10 yet.","All are answered in the issue. After that Codex read it three times. No fresh reader has seen the part on what an allocator needs itself.")
open(p,'w').write(s)
