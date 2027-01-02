import subprocess,glob
p='/tmp/gen/pr.md'; s=open(p).read()
def r(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a[:60]); s=s.replace(a,b)
n={d:len(glob.glob(f'/home/user/proverb/litmus-packages/{d}/*.json')) for d in ('threads','fibers','runtimes')}
r("`litmus-packages/threads`, 84",f"`litmus-packages/threads`, {n['threads']}")
r("`litmus-packages/fibers`, 54",f"`litmus-packages/fibers`, {n['fibers']}")
r("`litmus-packages/runtimes`, 39",f"`litmus-packages/runtimes`, {n['runtimes']}")
r("- The 188 examples are",f"- The {sum(n.values())} examples are")
r("and 53 of them don't parse yet","and 54 of them don't parse yet")
r("1120 rules, 2541 examples","1122 rules, 2541 examples")
r("and a second look at the answers five. All are answered on their threads. No fresh reader has seen the answers to the last five.","and two more looks at the answers nine. All are answered on their threads. No fresh reader has seen the answers to the last four, or the two rules on fairness that the owner decided after that (`select.turns` and `fiber.yield`).")
open(p,'w').write(s)
