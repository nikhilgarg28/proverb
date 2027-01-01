"""Audit exact inputs, diagnostics and corrected controls. No expectation blessing."""
import argparse, collections, csv, difflib, json
from copy import deepcopy
from migrate import corpus
from review import reviewed
from run import parse_errors, here, repairs, original, updated, sha, source

def check(result, corrected, case, expect):
    if result["exit"]==0:return "unexpected acceptance"
    if corrected["exit"]!=0:return "blocked control"
    if not expect:return "unconfirmed reason"
    if len(result["errors"])!=1:return "extra diagnostics"
    e=result["errors"][0]
    if e["code"]!=expect["code"]:return "wrong code"
    if (e["path"], e["line"], e["col"])!=(case["error"]["path"],expect["line"],expect["col"]):return "wrong location"
    actual=case["files"][e["path"]].splitlines()[e["line"]-1][e["col"]-1:]
    if not actual.startswith(expect["token"]):return "wrong token"
    if expect["contains"]!=case["error"]["contains"]:return "changed expectation"
    if expect["contains"] not in e[expect["field"]]:return "wrong reason"
    if expect.get("producer"):
        if e["label"]!=f"required by macro `{expect['producer']}`":return "wrong producer"
        if expect["request"] not in result["diagnostic"]:return "wrong request"
    return "verified rejection" 

def audit(name,folder):
    records=[json.loads(x) for x in (here/(name+".jsonl")).read_text().splitlines()]
    files=sorted(folder.glob("*.json"))
    assert len(files)==len(records)==(127 if name=="repairs" else 204)
    result={}
    for p,r in zip(files,records,strict=True):
        assert r["package"]==p.name and r["sha256"]==sha(p.read_bytes()),p
        assert (r["exit"],bool(r["errors"])) in [(0,False),(1,True)]
        case=source(p)
        payload=json.dumps([case["entry"],case["files"]],sort_keys=True)
        assert sha((r["identity"]+payload).encode())==r["key"]
        assert parse_errors(r["diagnostic"],case["entry"],case["files"])==r["errors"],p
        result[p.name]=r
    return result

def exercise(r,c,case,q):
    def outcome(bad=r,good=c,exp=q):
        return check(bad,good,case,exp)
    assert outcome()=="verified rejection"
    if q.get("producer"):
        assert outcome(exp=dict(q,producer="wrong"))=="wrong producer"
        assert outcome(exp=dict(q,request="missing request"))=="wrong request"
    assert outcome(good=dict(c,exit=1))=="blocked control"
    assert outcome(bad=dict(r,exit=0,errors=[]))=="unexpected acceptance"
    assert outcome(bad=dict(r,errors=2*r["errors"]))=="extra diagnostics"
    assert outcome(exp=dict(q,token="not the token"))=="wrong token"
    for field,val,why in (("code","P9999","wrong code"),("path","wrong.prvb","wrong location"),
                          ("line",0,"wrong location"),("col",0,"wrong location"),
                          (q["field"],"irrelevant reason","wrong reason")):
        altered=deepcopy(r)
        altered["errors"][0][field]=val
        # A matching source echo, warning or secondary label is insufficient.
        altered["diagnostic"]+="\n"+q["contains"]
        assert outcome(bad=altered)==why,(field,q)

def delta(path,files,new):
    lines=[]
    for name in sorted(set(files)|set(new)):
        lines.extend(difflib.unified_diff(files.get(name,"").splitlines(True),
                      new.get(name,"").splitlines(True),fromfile=path+"/before/"+name,
                      tofile=path+"/after/"+name,n=1))
    return "".join(lines)

def main():
    if not __debug__:
        raise SystemExit("Run without -O. This audit requires assertions.")
    parser=argparse.ArgumentParser()
    parser.add_argument("--strict",action="store_true",help="fail if any proposed requirement is unverified")
    args=parser.parse_args()
    frozen=audit("original",original)
    current=audit("current",updated)
    controls=audit("repairs",repairs)
    assert len({(r['revision'],r['identity']) for group in (frozen,current,controls) for r in group.values()})==1
    pins=reviewed()
    floor=source(here/"known-good.json")
    missed=[]
    for name,items in [("positive",current),("control",controls)]:
        for p in floor[name]:
            assert p.endswith(".accept.json")
            if items[p]["exit"]:missed.append(name+" "+p)
    rows=[]
    controls_diff=[]
    totals=collections.Counter()
    for p in corpus:
        case=source(updated/p.name)
        old=source(p)
        assert all(case[f]==old[f] for f in ("entry","question","spec","rfc"))
        assert ("error" in case)==("error" in old)==(".reject." in p.name)
        row=current[p.name]
        fix=None
        repaired=None
        if "error" in case:
            partner=p.name.replace(".reject.",".accept.")
            fix=controls[partner]
            repaired=source(repairs/partner)
            assert repaired["spec"]==case["spec"] and repaired["entry"]==case["entry"]
            assert set(repaired["files"])==set(case["files"]) and "error" not in repaired
            assert all(v==repaired["files"][k] for k,v in case["files"].items() if not k.endswith(".prvb"))
            diff=delta(p.name,case["files"],repaired["files"])
            assert diff and row["key"]!=fix["key"]
            controls_diff.append(diff)
            status=check(row,fix,case,pins.get(p.name))
            if status=="verified rejection":exercise(row,fix,case,pins[p.name])
        else:
            status="positive accepted" if not row['exit'] else "positive failed"
        totals[status]+=1
        first=(row['errors'] or [{}])[0]
        cf=(fix['errors'] or [{}])[0] if fix else {}
        rows.append([p.name,case["question"],", ".join(case["spec"]),old["files"]!=case['files'],
                     'reject' if frozen[p.name]["exit"] else 'accept',status,
                     case.get("error",{}).get("contains",""),first.get('code',''),first.get('title',''),
                     first.get('label',''),first.get('path',''),first.get('line',''),first.get('col',''),
                     len(row['errors']),'' if not fix else 'reject' if fix['exit'] else 'accept',
                     cf.get('code',''),cf.get('title','')])
    assert len(controls_diff)==127 and len(rows)==204
    with (here/'outcomes.csv').open('w') as out:
        w=csv.writer(out)
        w.writerow(["package","question","rules","changed_source","original_verdict","status","requested_reason","code","first_title","label","path","line","column","errors","control_verdict","control_code","control_title"])
        w.writerows(rows)
    (here/'repairs.diff').write_text("".join(controls_diff))
    print("Compiler",row["revision"],"with the same standard library for all 535 programs.")
    for name,records in [("Original",frozen),("Updated",current)]:
        passed=sum(k.endswith(".accept.json") and not v["exit"] for k,v in records.items())
        rejected=sum(k.endswith(".reject.json") and v["exit"] for k,v in records.items())
        print(name,passed,"of 77 positives accepted,",rejected,"of 127 negatives rejected")
    print(sum(not x["exit"] for x in controls.values()),"of 127 repaired programs accepted")
    print(dict(totals))
    print(len(pins),"reviewed negative cases,",totals["verified rejection"]*9+2*sum("producer" in q for q in pins.values()),"deliberately broken observations detected.")
    if totals["verified rejection"]!=len(pins):raise SystemExit("A reviewed expectation regressed")
    if missed:raise SystemExit("Previously accepted programs regressed\n"+"\n".join(missed))
    if args.strict and totals["verified rejection"]+totals["positive accepted"]!=204:
        raise SystemExit("Unverified draft cases remain")
if __name__=="__main__":main()
