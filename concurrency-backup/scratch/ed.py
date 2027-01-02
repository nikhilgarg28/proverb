p='/home/user/cells/compiler/crates/testkit/tests/std-refusals/cells.prvb'; s=open(p).read()
s=s.replace("pub struct Sent<T> {\n    x: T,\n}\n",'''pub struct Count {
    n: Cell<u32>,
}

impl Job for Count {
    type Output = ();

    fn run<t: ThreadId>(self) needs(&Current<t>, &mut Suspend) {}
}
''')
i=s.index("fn a_cell_stays"); j=s.index("\n}\n",i)+3
s=s[:i]+"fn a_cell_stays_on_its_thread(job: Count) -> Result<Thread<()>, Count> needs(&Spawn) {\n    spawn(job) //~ error[P0225]\n}\n"+s[j:]
s=s.replace("use std::cell::{Cell, CellId, PrimitiveCell, Right};\n","use std::cell::{Cell, CellId, PrimitiveCell, Right};\nuse std::thread::{Current, Job, Thread, ThreadId, spawn};\n")
open(p,'w').write(s)
