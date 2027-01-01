"""Compare all frozen inputs and report every functional or diagnostic change."""
from pathlib import Path
import os,json
migrations=json.loads(Path("migrations.json").read_text())
seen=set()
for group,n in [('original',204),('current',204),('repairs',127)]:
 def records(folder):
  return {row['package']:row for row in map(json.loads,(folder/(group+'.jsonl')).read_text().splitlines())}
 a,b=records(Path('../flow')),records(Path('.'))
 assert a.keys()==b.keys() and len(b)==n
 for key,new in b.items():
  old=a[key]
  assert new['revision']==os.environ['BASELINE_REVISION']
  label="repairs/"+key if group=="repairs" else key
  if group!="original" and label in migrations:
   assert migrations[label]==[old['sha256'],new['sha256']]
   seen.add(label)
   if group=="repairs" or key.endswith(".reject.json"):
    # Both halves must use the same migration and immutable metadata.
    assert ("repairs/"+key.replace(".reject.",".accept.")) in migrations
    assert key.replace(".accept.",".reject.") in migrations
    before=(Path("../flow")/group/key).read_bytes()
    after=(Path(group)/key).read_bytes()
    original,working=json.loads(before),json.loads(after)
    assert set(original["files"])==set(working["files"])=={"app/main.prvb"}
    original.pop("files")
    working.pop("files")
    assert original==working
    if group=="current":
     def code(path):return json.loads(path.read_text())["files"]["app/main.prvb"]
     bad=code(Path(group)/key)
     good=code(Path("repairs")/key.replace(".reject.",".accept."))
     if key=="member-without-requirement.reject.json":
      assert bad.replace("$total = $total.wrapping_add($me.$f.len());", "let _ = &$me.$f;")==good
     elif key=="type-decides-member.reject.json":
      assert bad.count("if f.ty == int")==1 and "-> &$(f.ty) { &self.$f }" in bad
      assert bad.replace("if f.ty == int", "if true")==good
     elif key=="function-contract-broken.reject.json":
      assert bad.replace("opaque($f($(f.arguments)))", "$f($(f.arguments))")==good
     elif key=="derived-model-not-required.reject.json":
      assert bad.replace("macro fn same<S>", "macro fn same<S: DerivedModel>")==good
     elif key=="requirement-message.reject.json":
      assert bad.count("join!(1u32, true)")==1
      assert bad.replace("join!(1u32, true)", "join!(1u32, 2u32)")==good
     elif key=="derived-model-written.reject.json":
      assert bad.split("\nimpl Model for Meters {")[0].replace("#[derive(Same)]", "#[derive(Model(derive(PartialEquiv, Equiv)), Same)]")==good
     else:
      assert key=="proof-left-to-search.reject.json"
      assert bad.replace("            $value\n","            $value # ($law)\n")==good
     assert bad!=good
   print("migration",label,*migrations[label])
  else:
   assert old["sha256"]==new["sha256"]
  if (old['exit'],old['diagnostic'],old['errors'])!=(new['exit'],new['diagnostic'],new['errors']):
   print(group,key,old['exit'],new['exit'],new['errors'][:1])

assert seen==set(migrations)
