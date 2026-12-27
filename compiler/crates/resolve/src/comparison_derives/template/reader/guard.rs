//! A proof field is checked against values read from the input. Its
//! proposition in valid_parts quantifies over *any* such readings.
//! Transport across reads_one connects these two statements. Keep the
//! remaining proof binders inside each transport: a later test can use
//! an earlier bound, for instance to index an array.
use super::{Declaration, Field, K, Reader, Tokens, join, quote};

pub(super) struct Guarded<'a> {
    cx: &'a Reader<'a>,
    receiver: &'a Tokens,
    fields: &'a [Field],
    guards: Vec<Guard>,
}

struct Guard {
    condition: Tokens,
    test: Tokens,
    data: usize,
    declaration: Tokens,
    // Each argument in the generated predicate is in declaration order.
    arguments: Vec<Arg>,
}

#[derive(Clone, Copy)]
enum Arg {
    Data(usize),
    Proof(usize),
}

fn numbered(stem: &str, i: usize) -> Tokens {
    Tokens::ident(format!("_{stem}{i}"))
}

impl<'a> Guarded<'a> {
    pub(super) fn new(
        decl: &Declaration<'_>,
        cx: &'a Reader<'a>,
        receiver: &'a Tokens,
        fields: &'a [Field],
    ) -> Self {
        let mut this = Self {
            cx,
            receiver,
            fields,
            guards: Vec::new(),
        };
        if fields.is_empty() {
            return this;
        }
        let mut args = vec![];
        let mut params = Tokens::default();
        let mut data = 0;
        for f in decl
            .decl
            .child(K::FieldList)
            .into_iter()
            .flat_map(|l| l.children())
            .filter(|f| f.kind() == K::Field)
        {
            let (Some(n), Some(t)) = (
                f.child(K::Ident),
                f.children().find(|n| n.kind().is_type_node()),
            ) else {
                continue;
            };
            let name = Tokens::capture(n, decl.text);
            let ty = Tokens::capture(t, decl.text);
            if let Some(p) = f
                .proof_annotation()
                .and_then(|v| v.children().find(|n| !n.is_token()))
            {
                let i = this.guards.len();
                let condition = Tokens::ident(format!("{}Condition{i}", cx.prefix));
                let test = Tokens::ident(format!("{}Check{i}", cx.prefix));
                let proposition = Tokens::capture(p, decl.text);
                let declaration =
                    quote!("logic fn "[condition]"("[params]") -> Prop { "[proposition]" }");
                this.guards.push(Guard {
                    condition,
                    test,
                    data,
                    declaration,
                    arguments: args.clone(),
                });
                params.splice(&quote!([name]":"[ty]","));
                args.push(Arg::Proof(i));
            } else if let Some(field) = fields.get(data) {
                let domain = if field.projection.is_empty() {
                    quote!([cx.logical]"::Snap<"[ty]">")
                } else {
                    ty
                };
                params.splice(&quote!([name]":"[domain]","));
                args.push(Arg::Data(data));
                data += 1;
            }
        }
        this
    }

    pub(super) fn declarations(&self) -> Tokens {
        let mut out = Tokens::default();
        for g in &self.guards {
            out.splice(&g.declaration);
        }
        out
    }

    pub(super) fn present(&self) -> bool {
        !self.guards.is_empty()
    }

    // At step k, k readings have been replaced with the universally
    // quantified ones. A motive also abstracts over the next reading.
    fn snapshot(k: usize, motive: bool, i: usize) -> Tokens {
        if i < k {
            numbered("v", i)
        } else if i == k && motive {
            quote!("_other")
        } else {
            quote!("snap!(" [numbered("value",i)] ")")
        }
    }

    fn condition(&self, i: usize, k: usize, motive: bool, abstract_proofs: bool) -> Tokens {
        let g = &self.guards[i];
        let args = join(
            g.arguments.iter().map(|a| match *a {
                Arg::Data(j) => quote!([Self::snapshot(k, motive, j)][self.fields[j].projection]),
                Arg::Proof(j) => numbered(if abstract_proofs { "prior" } else { "evidence" }, j),
            }),
            quote!(","),
        );
        quote!([self.receiver]"::"[g.condition]"("[args]")")
    }

    fn predicate(&self, i: usize, k: usize, motive: bool) -> Tokens {
        let mut p = Tokens::default();
        for j in 0..i {
            p.splice(&quote!("forall |"[numbered("prior",j)]": @(unfold!(" [self.condition(j,k,motive,true)] "))| "));
        }
        p.splice(&self.condition(i, k, motive, true));
        p
    }

    fn reads(&self, b: &Tokens, j: usize, value: &Tokens) -> Tokens {
        let f = &self.fields[j];
        let bytes = if f.tail {
            quote!([b])
        } else {
            quote!([self.cx.mem]"::part("[b]","[f.offset]","[f.width]")")
        };
        quote!("<"[f.ty]" as "[self.cx.mem]"::TryFromBytes>::reads("[bytes]","[value]")")
    }

    fn universal(&self, b: &Tokens, i: usize) -> Tokens {
        let n = self.guards[i].data;
        let mut p = Tokens::default();
        for j in 0..n {
            p.splice(&quote!("forall |"[numbered("v",j)]": "[self.cx.logical]"::Snap<"[self.fields[j].ty]">| "));
        }
        for j in 0..n {
            p.splice(&quote!([self.reads(b,j,&numbered("v",j))]" ==> "));
        }
        p.splice(&self.predicate(i, n, false));
        quote!("("[p]")")
    }

    pub(super) fn statements<'b>(&'b self, b: &'b Tokens) -> impl Iterator<Item = Tokens> + 'b {
        (0..self.guards.len()).map(move |i| self.universal(b, i))
    }

    fn equivalence(&self, xs: &Tokens, i: usize) -> Tokens {
        let g = &self.guards[i];
        let n = g.data;
        let (l, m) = (self.cx.logical, self.cx.mem);
        let actual = self.condition(i, 0, false, false);
        let all = self.universal(xs, i);
        let mut binders = Tokens::default();
        let mut inputs = Vec::new();
        for (j, field) in self.fields.iter().take(n).enumerate() {
            binders.splice(&quote!(","[numbered("v",j)]": "[l]"::Snap<"[field.ty]">"));
            inputs.push(Self::snapshot(0, false, j));
        }
        for j in 0..n {
            binders.splice(&quote!(","[numbered("r", j)]));
            inputs.push(numbered("read", j));
        }
        let start = if i == 0 {
            quote!("_holds")
        } else {
            let prior = join((0..i).map(|j| numbered("unused", j)), quote!(","));
            inputs.extend((0..i).map(|j| numbered("evidence", j)));
            quote!("|"[prior]"| _holds")
        };
        let mut transport = quote!("let _step0: @("[self.predicate(i,0,false)]") = "[start]";");
        for j in 0..n {
            let f = &self.fields[j];
            let eq = numbered("eq", j);
            transport.splice(&quote!(
                "let "[eq]" = "[m]"::reads_one<"[f.ty]">("[m]"::part(xs,"[f.offset]","[f.width]"),"
                [Self::snapshot(0,false,j)]","[numbered("v",j)]","[numbered("read",j)]","[numbered("r",j)]",_);"
                "let "[numbered("step",j+1)]": @("[self.predicate(i,j+1,false)]") = "[l]"::subst("[eq]", |_other: "[l]"::Snap<"[f.ty]">| "[self.predicate(i,j,true)]","[numbered("step",j)]");"
            ));
        }
        let args = join(inputs.into_iter(), quote!(","));
        let apply = if args.is_empty() {
            quote!("_all")
        } else {
            quote!("_all("[args]")")
        };
        quote!("let "[numbered("forward",i)]": @("[actual]" ==> "[all]") = |_holds"[binders]"| {"
            [transport][numbered("step",n)]" };"
            "let "[numbered("back",i)]": @("[all]" ==> "[actual]") = |_all| "[apply]";")
    }
}

impl Guarded<'_> {
    /// Reject invalid data before constructing a single field. Run tests
    /// in field order and retain the proof of each successful one.
    pub(super) fn check(
        &self,
        data: &Tokens,
        facts: &Tokens,
        steps: &Tokens,
        repr: &Tokens,
        valid: &Tokens,
        open: &Tokens,
    ) -> Tokens {
        let (m, l) = (self.cx.mem, self.cx.logical);
        let xs = quote!("xs");
        let mut out = quote!(
            "let _data = "[data]";"
            "let _tested_data: @("[repr]" ==> (_data <==> ("[facts]"))) = |_range| {"
            [steps]" _ };"
            "if !_data {
                let _opened: @("[repr]" ==> !unfold!(" [valid] ")) = |_range| {
                    let _fact = _tested_data(_range); _
                };
                let _bad: @("[repr]" ==> !"[valid]") = "[open]";
                let _tested: @("[repr]" ==> (false <==> "[valid]")) = |_range| {
                    let _known = _bad(_range); _
                };
                return false;
            }"
        );
        let mut read = 0;
        for (i, g) in self.guards.iter().enumerate() {
            for j in read..g.data {
                let f = &self.fields[j];
                let value = numbered("value", j);
                let arg = if f.tail {
                    quote!("&b")
                } else {
                    quote!([m]"::read_field<"[f.ty]">(&b,"[f.offset]")")
                };
                out.splice(&quote!(
                    "let "[numbered("known",j)]" = "[numbered("test",j)]"(_);"
                    "let "[value]" = "[arg]";"
                    "let "[numbered("read",j)]": @("[self.reads(&xs,j,&Self::snapshot(0,false,j))]") = _;"
                ));
            }
            read = g.data;
            let args = join(
                g.arguments.iter().map(|a| match *a {
                    Arg::Data(j) => quote!("&"[numbered("value", j)]),
                    Arg::Proof(j) => numbered("evidence", j),
                }),
                quote!(","),
            );
            let actual = self.condition(i, 0, false, false);
            let yes = numbered("yes", i);
            let op = numbered("op", i);
            let result = numbered("answer", i);
            let all = self.universal(&xs, i);
            out.splice(&quote!(
                "let "[yes]" = "[self.receiver]"::"[g.test]"("[args]");"
                "let "[op]" = prove!(" [actual]" === unfold!(" [actual] "));"
                "let "[result]": @("[yes]" <==> unfold!(" [actual] ")) = _;"
                "let "[numbered("proved",i)]": @("[yes]" <==> "[actual]") = "
                    [l]"::subst("[l]"::sym("[op]"), |_q:Prop| "[yes]" <==> _q,"[result]");"
                [self.equivalence(&xs,i)]
                "let "[numbered("equiv",i)]": @("[yes]" <==> "[all]") = "
                [m]"::guard_equivalent("[yes]","[numbered("proved",i)]","[numbered("forward",i)]","[numbered("back",i)]");"
            ));
            if i + 1 == self.guards.len() {
                // The last answer already is the result. Preserve its
                // equivalence instead of splitting the two cases again.
                out.splice(&quote!(
                    "let _opened: @("[repr]" ==> ("[yes]" <==> unfold!(" [valid] "))) = |_range| {
                        let _fact = _tested_data(_range); _
                    };
                    let _tested: @("[repr]" ==> ("[yes]" <==> "[valid]")) = "[open]";"
                    [yes]
                ));
                return out;
            }
            out.splice(&quote!(
                "if !"[yes]" {
                    let _opened: @("[repr]" ==> (unfold!(" [valid] ") ==> "[yes]")) = |_range, _all| {
                        let _u: @("[all]") = _;
                        let _v = "[numbered("back",i)]"(_u);
                        _
                    };
                    let _needed: @("[repr]" ==> ("[valid]" ==> "[yes]")) = "[open]";
                    let _tested: @("[repr]" ==> (false <==> "[valid]")) = |_range| {
                        let _known = _needed(_range); _
                    };
                    return false;
                }"
                "let "[numbered("evidence",i)]": @(unfold!(" [actual] ")) = _;"
                "let "[numbered("holds",i)]" = "[numbered("forward",i)]"(_);"
            ));
        }
        unreachable!("only records with proof fields use a guarded reader")
    }
}
