import re
s=open("e-probe/exfullright").read()
s=s.replace('use foundation::mem::{layout_size, layout_align, layout_fits};','').replace('use foundation::mem::{same_slice_at};','').replace('slice_of_list, USIZE_MAX','slice_of_list, USIZE_MAX,\n    layout_size, layout_align, layout_fits, same_slice_at')
s=s.replace('open logic fn slice_values<','// The map needs a fallback even for an impossible Uninit. A nonempty\n// slice supplies one. For an empty slice there need be no T at all.\nopen logic fn slice_values<')
s=s.replace('wrap<T>', 'wrap_slice<T>').replace('wrap<T:', 'wrap_slice<T:').replace('law<T', 'wrapped_slice_at<T').replace('inject<T','slice_injective<T')
s=s.replace('            \n','\n').replace('    }\n\n}', '    }\n}').replace('    }\n\n\n}', '    }\n}')
s=re.sub(r'\n{3,}', '\n\n',s)
s=s.replace('}\nlogic fn','}\n\nlogic fn').replace('}\nopen logic fn','}\n\nopen logic fn').replace('}\nimpl<','}\n\nimpl<')
s=s.replace('        let forward:', '        // Explicit bounds keep the element proofs under their quantifiers.\n        let forward:')
open("e-probe/clean","w").write(s)
i=s.index('        let _images',s.index('pub fn finish_mut'))
j=s.index('        let post:',i)
proof=s[i:j]
proof=proof.replace('write(y)','wrap_slice<T>(y)').replace('    ','',1)
proof='\n'.join(line[4:] if line.startswith('        ') else line for line in proof.splitlines())
helper="""#[attr(Erase)]
fn slice_images<T: ?Discard + ?Send>()
    gives(
        @(forall |y: Snap<[T]>| reinterprets<Slot<T>, T>(Slot::Init(y[0]), y[0])),
    )
{
""".replace('reinterprets<Slot<T>, T>(Slot::Init(y[0]), y[0])),','reinterprets<[Slot<T>], [T]>(wrap_slice<T>(y), y)),\n        @(forall |y: Snap<[T]>| reinterprets<[T], [Slot<T>]>(y, wrap_slice<T>(y))),')+proof+'\n}\n\n'
s=s[:i]+'        slice_images<T>();\n'+s[j:]
k=s.rindex('impl<T: ?Discard')
open("e-probe/factored","w").write(s[:k]+helper+s[k:])
