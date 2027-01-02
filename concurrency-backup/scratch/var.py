import json,subprocess,sys
f='litmus-packages/using-period/a-period-of-its-own.accept.json'; d=json.load(open(f)); src=d['files']['app/main.prvb']
for a,b in [("@(s === s), @(Self::kept(self, kept)), &Needs","@(<Session as Period>::over(s)), @(Self::kept(self, kept)), &Needs"),("@(s === s), @(Self::kept(self, kept)), &Needs","@(s === s), @(Self::kept(self, kept)), &Self::Needs"),("@(s === s), @(Self::kept(self, kept)), &Needs, &mut NeedsMut, &mut Holds","@(s === s), @(true), &Needs, &mut NeedsMut, &mut Holds"),("needs(Body, @(s === s), @(Self::kept(self, kept))","needs((), @(s === s), @(Self::kept(self, kept))"),(") -> Prop { true }",") -> Prop { _v === _v }")]:
    assert a in src; d['files']['app/main.prvb']=src.replace(a,b); json.dump(d,open('/tmp/w10/v.json','w'))
    r=subprocess.run(['python3','/tmp/w10/one.py','/home/user/sc/compiler/target/debug/proverb','/tmp/w10/v.json'],capture_output=True,text=True).stdout
    print(b[:70],'=>',[l for l in r.splitlines() if l.startswith('error')])
