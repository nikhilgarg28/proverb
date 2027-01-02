import sys,re,subprocess; sys.path.insert(0,'/private/tmp/claude-502/s/801050183168/scratchpad')
from res import go
C='compiler/crates/'
p=C+'syntax/src/items.rs'; s=open(p).read()
o='''                P::type_element,
            );
        }
        self.close(m, entry);'''
assert s.count(o)==1
s=s.replace(o,'''                P::type_element,
            );
        }
        if entry == Variant && self.eat(Eq) {
            self.eat(Minus);
            self.expect(Int, "the integer tag");
        }
        self.close(m, entry);'''); open(p,'w').write(s)
go(C+'syntax/tests/configuration.rs',[lambda a,b:a+'    }\n}\n\n#[test]\n'+b])
go(C+'types/tests/types.rs',[lambda a,b:a+'}\n\n#[test]\n'+b])
g=lambda a,b:a+'}\n",\n    );\n}\n\n#[test]\n'+b
go(C+'fmt/tests/style.rs',[g,g,lambda a,b:a+'\n#[test]\n'+b])
# the evaluator's own tests are main's; the macro ones get a file of their own
mac=subprocess.check_output(['git','show','origin/codex/typed-macros-build:'+C+'eval/tests/forms.rs'],text=True)
new=subprocess.check_output(['git','show','832293dc6e:'+C+'eval/tests/forms.rs'],text=True)
open(C+'eval/tests/forms.rs','w').write(new)
names=set(re.findall(r'\nfn (\w+)\(',new))
parts=re.split(r'(?m)^(?=#\[test\]$)',mac)
keep=[parts[0]]+[q for q in parts[1:] if re.search(r'\nfn (\w+)\(',q)[1] not in names]
for q in parts[1:]: print(re.search(r'\nfn (\w+)\(',q)[1], 'keep' if q in keep else 'in main')
open(C+'eval/tests/expressions.rs','w').write(''.join(keep))
print(parts[0][:3000])
