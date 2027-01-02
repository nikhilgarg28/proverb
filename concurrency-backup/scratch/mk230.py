import json,os
T="#[derive(Phantom)]\nstruct Token { _seal: () }\n\n"
U=T+"// The token lies here, or is away.\n#[derive(Phantom)]\nunion Place<D: Phantom> {\n    Here(D),\n    Away,\n}\n\n"
R="trait Rule {\n    type Kept: Phantom;\n}\n\n"
P="types.class.phantom"
C={
"union-of-permissions.accept":("Can a union say whether a permission is there, and take no bytes?",[P,"types.union"],
 U+"fn take<D: Phantom>(p: Place<D>) -> D\n    needs(@(matches!(p, Place::Here(_))))\n{\n    match p {\n        Place::Here(d) => d,\n        Place::Away => unreachable(_),\n    }\n}\n\nstruct Word { value: u32, lies: Place<Token> }\n\nfn main() -> u32 {\n    let p: Place<Token> = Place::Here(Token { _seal: () });\n    let _token = take(p);\n    if size_of<Word>() == 4 { 4 } else { 0 }\n}\n",None),
"union-with-bytes.reject":("Is a union refused as `Phantom` when a variant has bytes?",[P],
 "#[derive(Phantom)]\nunion Place {\n    Here(u32),\n    Away,\n}\n","runtime type"),
"enum-of-two-variants.reject":("Is an enum of two variants refused as `Phantom`, although neither has a field?",[P],
 "#[derive(Phantom)]\nenum Place {\n    Here,\n    Away,\n}\n","runtime type"),
"unknown-variant-read.reject":("Can a program take a permission out of a union without a proof that it is there?",[P,"ops.union"],
 T+"#[derive(Phantom)]\nunion Place {\n    Here(Token),\n    Away,\n}\n\nfn take(p: Place) -> Token {\n    match p {\n        Place::Here(t) => t,\n        Place::Away => unreachable(_),\n    }\n}\n","no fact in scope proves"),
"parameters-and-associated-types.accept":("Does a value have no bytes in generic code where its type is a parameter or an associated type with the bound `Phantom`?",[P,"erase.phantom"],
 T+R+"struct ByToken {}\n\nimpl Rule for ByToken { type Kept = Token; }\n\n#[derive(Phantom)]\nstruct Claim<D: Phantom> { kept: D }\n\n#[attr(Erase)]\nfn wrap<R: Rule>(k: <R as Rule>::Kept) -> Claim<<R as Rule>::Kept> { Claim { kept: k } }\n\nfn main() -> u32 {\n    let _c = wrap<ByToken>(Token { _seal: () });\n    3\n}\n",None),
"argument-with-bytes.reject":("Is a type with bytes refused as the argument of a parameter with the bound `Phantom`?",[P],
 "fn pass<D: Phantom>(d: D) -> D { d }\n\nfn main() {\n    let _ = pass(3u32);\n}\n","Phantom"),
"associated-type-with-bytes.reject":("May an implementation give a type with bytes where the trait has the bound `Phantom`?",[P],
 R+"struct ByNumber {}\n\nimpl Rule for ByNumber { type Kept = u32; }\n","declared `Phantom`"),
"dropped-when-nothing-happens.accept":("May a union be dropped without knowing its variant when no variant does anything on being dropped?",["ops.union","values.drop.union"],
 T+"#[derive(Phantom)]\nunion Place {\n    Here(Token),\n    Away,\n}\n\nfn lose(_p: Place) {}\n",None),
"dropped-when-one-has-cleanup.reject":("Is a union of unknown variant refused where it would be dropped, when one variant has a `drop`?",["ops.union","values.drop.union"],
 "struct Loud { n: u32 }\n\nimpl Drop for Loud {\n    type Needs = ();\n    type NeedsMut = ();\n    type Gives = ();\n    fn drop(&mut self) needs(&Self::Needs, &mut Self::NeedsMut) gives(Self::Gives) {}\n}\n\nunion Slot {\n    Full(Loud),\n    Empty,\n}\n\nfn lose(_s: Slot) {}\n","variant"),
"trait-argument-with-bytes.reject":("May an implementation give a type with bytes for a trait's parameter with the bound `Phantom`?",[P],
 "trait Keeps<D: Phantom> {\n    fn keep(&self, d: D) -> D { d }\n}\n\nstruct Shelf { n: u32 }\n\nimpl Keeps<u32> for Shelf {}\n","declared `Phantom`"),
"where-on-an-associated-type.reject":("Can a `where` clause ask for `Phantom` of an associated type?",[P],
 "trait Rule {\n    type Kept;\n}\n\nfn hand<R: Rule>(k: <R as Rule>::Kept) -> <R as Rule>::Kept\nwhere\n    <R as Rule>::Kept: Phantom,\n{\n    k\n}\n","Phantom"),
"dropped-when-linear.reject":("Is a union of unknown variant refused where it would be dropped, when one variant holds a value that must be used up?",["ops.union","values.drop.union"],
 "#[derive(Phantom, !Discard)]\nstruct Debt { _seal: () }\n\n#[derive(Phantom, !Discard)]\nunion Place {\n    Here(Debt),\n    Away,\n}\n\nfn lose(_p: Place) {}\n","linear"),
"dropped-at-a-type-parameter.reject":("Is a union of unknown variant refused where it would be dropped, when a variant holds a value of a type parameter?",["ops.union","values.drop.union"],
 "#[derive(Phantom)]\nunion Place<D: Phantom> {\n    Here(D),\n    Away,\n}\n\nfn lose<D: Phantom>(_p: Place<D>) {}\n","variant"),
"assigned-when-nothing-happens.accept":("May a union of unknown variant be written over when no variant does anything on being dropped?",["ops.union"],
 T+"#[derive(Phantom)]\nunion Place {\n    Here(Token),\n    Away,\n}\n\nfn clear(p: &mut Place) {\n    p = Place::Away;\n}\n",None),
"erased-drop-of-a-parameter.reject":("May an erased function drop a value whose type is a type parameter?",["fn.erase"],
 "#[attr(Erase)]\nfn lose<D: Phantom>(_d: D) {}\n","drop"),
"arrays-and-nested-unions.accept":("Are an array of permissions and a union inside a union `Phantom`?",[P],
 U+"#[derive(Phantom)]\nstruct Row { tokens: [Token; 3], nested: Place<Place<Token>> }\n\nstruct Held { n: u32, row: Row }\n\nfn main() -> u32 {\n    if size_of<Held>() == 4 { 4 } else { 0 }\n}\n",None),
}
d='litmus-packages/phantom-parts'; os.makedirs(d,exist_ok=True)
for n,(q,s,src,e) in C.items():
    o={"question":q,"spec":s,"rfc":"0230","entry":"app","files":{"app/main.prvb":src}}
    if e: o["error"]={"path":"app/main.prvb","contains":e}
    json.dump(o,open(f'{d}/{n}.json','w'),indent=1); open(f'{d}/{n}.json','a').write('\n')
