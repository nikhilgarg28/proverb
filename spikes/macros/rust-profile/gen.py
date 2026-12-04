import random
random.seed(1)
N_STRUCT, N_ENUM = 200, 60
prims = ["u64","i32","String","bool","f64","Vec<u8>","Option<String>","Vec<String>"]
out = ["#![allow(dead_code)]",
       '#[cfg(feature = "serde")] use serde::{Serialize, Deserialize};', ""]
ATTR = '#[cfg_attr(feature = "std", derive(Debug, Clone, PartialEq))]\n#[cfg_attr(feature = "serde", derive(Serialize, Deserialize))]'
names = []
for i in range(N_STRUCT):
    nf = random.randint(4, 12)
    fields = []
    for j in range(nf):
        t = random.choice(prims)
        if names and random.random() < 0.2:
            t = random.choice(names[-10:])            # nest an earlier type
            if random.random() < 0.5: t = "Vec<%s>" % t
        fields.append("    pub f%d: %s," % (j, t))
    out += [ATTR, "pub struct S%d {" % i] + fields + ["}", ""]
    names.append("S%d" % i)
for i in range(N_ENUM):
    vs = []
    for j in range(random.randint(3, 8)):
        r = random.random()
        if r < 0.3: vs.append("    V%d," % j)
        elif r < 0.6: vs.append("    V%d(%s)," % (j, random.choice(prims + names[:50])))
        else: vs.append("    V%d { a: %s, b: %s }," % (j, random.choice(prims), random.choice(prims + names[:50])))
    out += [ATTR, "pub enum E%d {" % i] + vs + ["}", ""]
    names.append("E%d" % i)
# force use so generic code is instantiated
out.append('#[cfg(feature = "serde")]\npub fn roundtrip(input: &str) -> usize {\n    let mut n = 0;')
for nm in names:
    out.append("    if let Ok(v) = serde_json::from_str::<%s>(input) { n += serde_json::to_string(&v).map(|s| s.len()).unwrap_or(0); }" % nm)
out.append("    n\n}")
out.append('#[cfg(feature = "std")]\npub fn touch_std(input: &str) -> usize {\n    let _ = input; 0\n}')
open("src/lib.rs","w").write("\n".join(out)+"\n")
print(len(out), "lines;", sum(1 for l in out if l.startswith("    pub f")), "struct fields")
