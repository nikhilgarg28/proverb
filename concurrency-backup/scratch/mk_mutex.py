import re
s=open('/home/user/mx7/std/sync/mutex_impl.prvb').read()
src=open('/dev/stdin').read()
t=s[s.index("impl<A: ?Discard> Fungible for Locked<A>"):]
t=t.replace("v.a === s.way.lock.a","v.v === s.way.v").replace("Option::Some(u) => u.a === s.lock.a","Option::Some(u) => u.v === s.v")
# lock enter
a=t.index("        let (seat, key) = hold<"); b=t.index("        (x, Unlock {",a); e=t.index("\n",b)
t=t[:a]+'''        let _order = in_order();
        let mut right = take<{ self.way.w }, { self.way.v }, T>(&self.way.word, &self.way.claim)
            # (self.way.is_w, _, _);
        let x = lend_exclusive<k, T>(&mut self.way.value.get_mut(&mut right));
        (x, Unlock { v: self.way.v, right }) # (held, _, _)'''+t[e:]
# lock exit
a=t.index("        let there: @(kept.a"); b=t.index("    }\n}",a)
t=t[:a]+'''        let there: @(kept.v === self.way.v) = fits;
        let Unlock { v: _v, right } = kept;
        free<{ self.way.w }, { self.way.v }, T>(&self.way.word, &self.way.claim, right by there)
            # (self.way.is_w)
'''+t[b:]
a=t.index("        match try_hold<"); b=t.index("            Option::None => (Option::None",a)
t=t[:a]+'''        match try_take<{ self.w }, { self.v }, T>(&self.word, &self.claim) # (self.is_w) {
            Option::Some(right) => {
                let mut right = right;
                let x = lend_exclusive<k, T>(&mut self.value.get_mut(&mut right));
                (Option::Some(x), Option::Some(Unlock { v: self.v, right })) # (held, _, _)
            },
'''+t[b:]
a=t.index("                let there: @(u.a"); b=t.index("            },",a)
t=t[:a]+'''                let there: @(u.v === self.v) = _;
                let Unlock { v: _v, right } = u;
                free<{ self.w }, { self.v }, T>(&self.word, &self.claim, right by there)
                    # (self.is_w)
'''+t[b:]
open('/home/user/mu/std/sync/mutex_impl.prvb','w').write(src+t)
