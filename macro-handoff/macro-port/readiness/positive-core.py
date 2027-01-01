"""Check selected effects that a no-op reporter or a string length cannot distinguish."""
import json, pathlib, subprocess, sys, os
if not __debug__: raise SystemExit(1)
root=pathlib.Path(sys.argv[1]).resolve()
expected={
    "derive-by-macro":["P"],
    "derive-macro-by-name":["P!"],
    "name-as-expression":["P!"],
    "subject-bound-on-parameter":["P"],
    "function-forward":["add"],
    "fill-match":["value","ref"],
    "expr-source":["check failed: n > 0u32"],
    "source-compared":["check failed"],
    "fill-for":[],
    "assignment-in-braces":[],
}
def values(tree,key):
    if isinstance(tree,dict):
        for k,v in tree.items():
            if k==key: yield v
            yield from values(v,key)
    if isinstance(tree,list):
        for v in tree: yield from values(v,key)
for key,want in expected.items():
    folder=root/key
    proc=subprocess.run([os.environ["BASELINE_DRIVER"],"elab","--core","app/main.prvb"],cwd=folder,capture_output=True,timeout=120)
    (folder/"elab.log").write_bytes(proc.stderr)
    proc.check_returncode()
    (folder/"core.json").write_bytes(proc.stdout)
    d=json.loads(proc.stdout)["program"]
    texts={x["name"]:x["init"]["const"]["c"]["str"]["value"] for x in d["statics"] if x["ty"]=="str"}
    assert sorted(texts.values())==sorted(want), (key,texts)
    bodies=dict(d["bodies"])
    f=bodies.get("main::f")
    if key=="fill-match":
        b=bodies["main::observed"]
        assert list(values(b,"g"))==["main::note","main::note","main::both"]
        assert [texts[x["x"]] for x in values(b,"stat")]==want
    if key=="fill-for":
        assert list(values(f,"g"))==["main::P::get_x","main::P::get_y"]
    if key=="assignment-in-braces":
        assert [a["r"]["use"]["o"]["const"]["c"]["int"]["value"] for a in values(f,"assign") if a["p"]=={"loc":{"x":"x"}}]==["0","1"]
    if key in ("source-compared","expr-source"):
        assert list(values(f,"g")).count("main::report")== (2 if key=="source-compared" else 1)
    print(key,"ok")
