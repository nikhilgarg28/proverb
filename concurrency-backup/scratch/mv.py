s=open('std/cell.prvb').read()
a=s.index("// ---------------------------------------------------------------------\n// What atomic steps read and write"); b=s.index("// ---------------------------------------------------------------------\n// Rights that several may hold\n")
t=s[a:b]; s=s[:a]+s[b:]
s=s.replace("use foundation::mem::Ptr;\nuse std::lifetime::{Lifetime, Ref};\n","use foundation::mem::Ptr;\n").replace("use std::sync::lock::Guards;\n","use std::sync::atom::{Atom, Compare, may_read, may_write};\nuse std::sync::lock::Guards;\n")
open('std/cell.prvb','w').write(s)
i=t.index("// The types with atomic steps:")
t="""// What atomic steps read and write (`std.cell.atomic`).

use foundation::corp::atomic::{Bits, StepOrder};
use foundation::mem::Ptr;
use std::lifetime::{Lifetime, Ref};
use std::logical::Snap;
use std::sync::atom::known::Known;

mod known;

"""+t[i:].rstrip()+"\n"
import os
os.makedirs('std/sync/atom',exist_ok=True)
open('std/sync/atom.prvb','w').write(t)
open('std/sync/atom/known.prvb','w').write("// Seals the traits of atom.prvb: this module is private to it. The compiler has\n// to know the types that they hold of.\n\npub trait Known {}\n")
p='std/sync/atomic.prvb'; s=open(p).read(); s=s.replace("use std::cell::{Atom, Compare, may_read, may_write};","use std::sync::atom::{Atom, Compare, may_read, may_write};"); open(p,'w').write(s)
