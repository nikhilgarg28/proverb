use super::*;

fn sample(s: &mut Store) -> Id {
    let nat = s.constant("Nat", &[]);
    let succ = s.constant("Nat.succ", &[]);
    let one = s.nat("1");
    let x = s.app(succ, one);
    let eq = s.constant("Eq", &[1]);
    let c = s.call(eq, &[nat, x, x]);
    let body = s.bound(0);
    let lam = s.lam(nat, body);
    let t = s.sort(0);
    s.let_e(t, lam, c)
}

/// Core nodes: a struct value of shape `Point { x: Nat }` whose field
/// is a variable, then its field.
fn core_sample(s: &mut Store) -> Id {
    let nat = s.constant("Nat", &[]);
    let scalar = s.mk_node(tag::SHAPE_SCALAR, &[nat.0]);
    let x = s.sym("x");
    let part = s.mk_node(tag::SHAPE_PART, &[x.0, scalar.0]);
    let (point, parts) = (s.sym("Point"), s.list(&[part.0]));
    let shape = s.mk_node(tag::SHAPE_RECORD, &[point.0, parts.0]);
    let v = s.sym("v");
    let var = s.var(v);
    let values = s.list(&[var.0]);
    let rec = s.mk_node(tag::RECORD, &[shape.0, values.0]);
    s.mk_node(tag::FIELD, &[rec.0, x.0])
}

#[test]
fn equal_terms_have_one_id() {
    let mut s = Store::new();
    let a = sample(&mut s);
    let held = (s.len(), s.counts());
    assert_eq!(sample(&mut s), a);
    assert_eq!((s.len(), s.counts()), held);
}

/// A call has one form, however it is made, and is read whole.
#[test]
fn a_call_has_one_form() {
    let mut s = Store::new();
    let f = s.constant("f", &[]);
    let [a, b, c] = ["1", "2", "3"].map(|n| s.nat(n));
    let whole = s.call(f, &[a, b, c]);
    let part = s.call(f, &[a, b]);
    assert_eq!(s.app(part, c), whole);
    let part = s.app(f, a);
    assert_eq!(s.call(part, &[b, c]), whole);
    assert_eq!(s.call(f, &[]), f);
    assert_eq!(s.spine(whole), (f, Ids::from_slice(&[a, b, c])));
    assert_eq!(s.spine(f), (f, Ids::new()));
    assert_eq!(s.mk(s.view(whole)), whole);
    let mut seen = vec![];
    s.children(whole, &mut |part| seen.push(part));
    assert_eq!(seen, [f, a, b, c]);
    let changed = s.map_children(whole, &mut |_, x, _| if x == b { f } else { x });
    assert_eq!(changed, s.call(f, &[a, f, c]));
}

/// Calls on both sides of the number of arguments that a tag has room for,
/// made at once and in parts, in one store and over another.
#[test]
fn a_call_may_have_any_number_of_arguments() {
    let mut s = Store::new();
    let f = s.constant("f", &[]);
    let args: Vec<Id> = (0..600).map(|i| s.bound(i)).collect();
    let made = |s: &mut Store| {
        for n in [1, 2, 253, 254, 255, 256, 257, 600] {
            let whole = s.call(f, &args[..n]);
            assert_eq!(s.spine(whole), (f, Ids::from_slice(&args[..n])));
            assert_eq!(s.info(whole).loose(), n as u32);
            for first in [1, n / 2, n - 1] {
                let start = s.call(f, &args[..first]);
                assert_eq!(s.call(start, &args[first..n]), whole, "{first} of {n}");
            }
        }
    };
    made(&mut s);
    let held = s.counts();
    made(&mut s);
    assert_eq!(s.counts(), held);
    let back = Store::read(&s.write()).unwrap();
    assert_eq!(back.counts(), held);
    let mut over = Store::over_sealed(Arc::new(back));
    made(&mut over);
    assert_eq!(over.counts(), held);
    // a store read without its table makes it at the first lookup
    let mut over = Store::over_sealed(Arc::new(Store::read_unindexed(&s.write()).unwrap()));
    made(&mut over);
    assert_eq!(over.counts(), held);
}

/// What fits is in the id, and what doesn't has a node or a name.
#[test]
fn small_terms_are_their_ids() {
    let mut s = Store::new();
    let digits = |n: u32| n.to_string();
    let small = ["0", "7", &digits(Numeral::SMALL - 1)].map(|n| s.nat(n));
    assert_eq!(s.counts(), Counts::default());
    let long = [
        &digits(Numeral::SMALL),
        "007",
        &digits(u32::MAX),
        "99999999999999999999",
    ]
    .map(|n| s.nat(n));
    assert_eq!(s.counts().names, 4);
    let read = |s: &Store, id| match s.view(id) {
        View::Nat { value } => (s.digits(value).into_owned(), value.number()),
        v => panic!("a numeral: {v:?}"),
    };
    assert_eq!(read(&s, small[1]), ("7".into(), Some(7)));
    assert_eq!(read(&s, long[1]), ("007".into(), None));
    assert_eq!(read(&s, long[2]), ("4294967295".into(), None));
    assert_eq!(read(&s, long[3]).0, "99999999999999999999");
    let near = s.constant("c", &[1]);
    assert!(near.is_leaf());
    // more lists than a constant's id has room for
    for i in 0..node::NEAR_LISTS {
        s.list(&[i, i]);
    }
    let far = s.constant("c", &[2]);
    assert!(!far.is_leaf() && s.len() == 1);
    assert_eq!(s.constant("c", &[2]), far);
    assert_eq!(s.mk(s.view(far)), far);
    assert_eq!(s.mk(s.view(near)), near);
    let mut back = Store::read(&s.write()).unwrap();
    assert_eq!(back.constant("c", &[2]), far);
    assert_eq!(back.nat("007"), long[1]);
    // the far one is near in a store with few lists
    let mut few = Store::new();
    let copied = few.copy(&s, far, &mut Copying::new(&s, &few));
    assert!(copied.is_leaf());
    assert_eq!(copied, few.constant("c", &[2]));
}

#[test]
fn a_written_store_reads_back() {
    let mut s = Store::new();
    let a = sample(&mut s);
    let core = core_sample(&mut s);
    let file = s.write();
    let back = Arc::new(Store::read(&file).unwrap());
    assert_eq!((back.len(), back.counts()), (s.len(), s.counts()));
    let mut over = Store::over_sealed(back.clone());
    // what the base holds keeps its id; new terms come after
    assert_eq!(sample(&mut over), a);
    assert_eq!(core_sample(&mut over), core);
    assert_eq!(over.counts(), s.counts());
    let extra = over.app(a, a);
    assert_eq!(extra.place(), Some(s.counts().places));
    assert_eq!(over.view(a), s.view(a));
    assert_eq!(over.name(Sym(1)), s.name(Sym(1)));
    assert!(over.extends(&s) && !s.extends(&over));
    // writing the same terms gives the same bytes
    let mut again = Store::over_sealed(back);
    sample(&mut again);
    assert_eq!(again.write(), file);
}

#[test]
fn infos_say_what_a_term_holds_and_read_back() {
    let mut s = Store::new();
    let a = sample(&mut s);
    let c = core_sample(&mut s);
    let nat = s.constant("Nat", &[]);
    let (b0, b2) = (s.bound(0), s.bound(2));
    let open = s.app(b0, b2);
    let under = s.lam(nat, open);
    let hole = s.hole(3);
    let with_hole = s.app(under, hole);
    let x = s.sym("x");
    let var = s.var(x);
    let named = s.app(var, var);
    assert!(s.info(named).has_var() && s.info(named).has_core());
    assert!(!s.info(named).has_other_core());
    let mixed = s.app(named, with_hole);
    assert!(s.info(mixed).has_var() && s.info(mixed).has_other_core());
    // closed, with nothing of Core
    assert_eq!(s.info(a), Info::default());
    assert!(s.info(c).has_var() && !s.info(c).has_hole() && s.info(c).closed());
    assert!(s.info(c).has_core() && !s.info(a).has_core() && !s.info(open).has_core());
    assert_eq!(s.info(open).loose(), 3);
    assert_eq!(s.info(under).loose(), 2);
    assert!(s.info(with_hole).has_hole() && !s.info(with_hole).has_var());
    assert!(s.info(with_hole).has_core());
    assert_eq!(s.info(with_hole).loose(), 2);
    // a term may hold each of its parts, and no part of a kind it lacks
    for id in s.nodes() {
        let whole = s.info(id);
        s.children(id, &mut |part| {
            assert!(whole.may_hold(s.info(part)), "{part:?} in {id:?}");
        });
    }
    assert!(!s.info(a).may_hold(s.info(var)) && !s.info(a).may_hold(s.info(hole)));
    assert!(!s.info(named).may_hold(s.info(hole)) && s.info(named).may_hold(s.info(b2)));
    // a store that is read works them out alike
    let back = Store::read(&s.write()).unwrap();
    assert!(back.nodes().eq(s.nodes()));
    for id in s.nodes() {
        assert_eq!(back.info(id), s.info(id), "{id:?}");
    }
}

/// A loose bound range past what a node has room for is told as endless, and
/// stays so under binders.
#[test]
fn a_great_loose_range_is_told_as_endless() {
    let mut s = Store::new();
    let nat = s.constant("Nat", &[]);
    let far = s.bound(40_000);
    assert_eq!(s.info(far).loose(), u32::MAX);
    let under = s.lam(nat, far);
    assert_eq!(s.info(under).loose(), u32::MAX);
    let near = s.bound(30_000);
    let under = s.lam(nat, near);
    assert_eq!(s.info(under).loose(), 30_000);
}

/// Every number is an id of the store, of the sort it is, or is refused.
#[test]
fn only_an_id_is_found() {
    let mut s = Store::new();
    sample(&mut s);
    core_sample(&mut s);
    let zeros = s.sym("7a");
    let ids: HashMap<u32, Sort> = s.nodes().map(|id| (id.0, s.sort_of(id))).collect();
    let over = Store::over_sealed(Arc::new(s));
    for id in 0..=(over.counts().places + 1) << 4 {
        let found = [Sort::Term, Sort::Shape, Sort::Part].map(|sort| over.find(id, sort));
        if id & tag::KIND >= tag::NODES {
            let is = ids.get(&id).copied();
            let sorts = [Sort::Term, Sort::Shape, Sort::Part].map(|sort| is == Some(sort));
            assert_eq!(found.map(|id| id.is_some()), sorts, "{id:#x}");
        }
        assert!(found.iter().flatten().all(|found| found.0 == id));
    }
    let names = over.counts().names;
    let find = |id| over.find(id, Sort::Term).is_some();
    assert!(find(((names - 1) << 4) | tag::VAR) && !find((names << 4) | tag::VAR));
    // a name that is no numeral, as one, and kinds that no term has
    assert!(!find((2 * zeros.0 + 1) << 4 | tag::NAT));
    assert!(!find(6) && !find(7));
}

#[test]
fn temporary_layers_preserve_offsets_without_adopting_sibling_ids() {
    let mut lib = Store::new();
    let nat = lib.constant("Nat", &[]);
    let mut program = Store::over_sealed(Arc::new(lib));
    let one = program.nat("1");
    let one = program.app(nat, one);
    let before = program.lineage();
    let shared = Arc::new(program);
    let mut worker = Store::over_sealed(shared.clone());
    let mut output = Store::over_sealed(shared.clone());
    let other = worker.constant("other", &[2]);
    let fun = output.constant("f", &[1]);
    assert_eq!(other, fun);
    let call = output.app(fun, one);
    let info = output.info(call);
    let sibling = worker.lineage();
    assert!(!output.rejoin(Arc::new(Store::new())));
    assert!(!output.rejoin(shared.clone()));
    assert_eq!(output.lineage().len(), 3);
    drop(worker);
    assert!(output.rejoin(shared));
    assert_eq!(output.lineage().len(), before.len());
    assert_eq!(
        kept(&sibling, &output.lineage()),
        before.last().unwrap().counts
    );
    assert_eq!(output.constant("Nat", &[]), nat);
    assert_eq!(output.constant("f", &[1]), fun);
    assert_eq!(output.app(fun, one), call);
    assert_eq!(output.info(call), info);
    assert_ne!(output.constant("other", &[2]), other);
}

/// However often a store is sealed, few layers are left, and they hold
/// and find what a layer for each would.
#[test]
fn sealing_keeps_ids_and_few_layers() {
    let mut lib = Store::new();
    sample(&mut lib);
    let mut merged = Store::over_sealed(Arc::new(Store::read(&lib.write()).unwrap()));
    let mut flat = Store::new();
    sample(&mut flat);
    let make = |st: &mut Store, round: u32| -> Vec<Id> {
        let make = |i: u32| {
            let f = st.constant(&format!("f{round}"), &[i]);
            // too large for an id, so that each is a name
            let x = st.nat(&format!(
                "{}",
                1_000_000_000_000 + u64::from(i * round % 50)
            ));
            st.app(f, x)
        };
        (0..round * 7 % 23).map(make).collect()
    };
    let mut lineages = vec![merged.lineage()];
    let mut held = vec![];
    for round in 0..200 {
        assert_eq!(make(&mut merged, round), make(&mut flat, round));
        let sealed = merged.seal();
        // what a snapshot holds is copied and not taken
        if round % 3 == 0 {
            held.push((sealed.clone(), sealed.write()));
        }
        merged = Store::over_sealed(sealed);
        let now = merged.lineage();
        for old in &lineages {
            assert!(grown(old, &now));
            assert_eq!(kept(old, &now), now[old.len() - 1].counts);
        }
        // each is brought up to the store it is of, and to no other
        let mut caught = now.clone();
        for old in &mut lineages {
            assert!(!merged.catch_up(old));
        }
        make(&mut merged, 1000 + round);
        make(&mut flat, 1000 + round);
        assert!(merged.catch_up(&mut caught));
        assert_eq!(caught, merged.lineage());
        lineages.push(now);
    }
    assert_eq!(merged.lineage().len(), 202);
    let layers = merged.below.sealed.len();
    assert!(layers <= 6, "{layers} layers");
    assert_eq!(merged.write(), flat.write());
    assert!(merged.nodes().eq(flat.nodes()));
    assert!((flat.nodes()).all(|id| merged.info(id) == flat.info(id)));
    for round in 0..200 {
        assert_eq!(make(&mut merged, round), make(&mut flat, round));
    }
    assert_eq!(merged.counts(), flat.counts());
    for (store, written) in held {
        assert_eq!(store.write(), written);
    }
}

/// What a term names is found also where the name is in its id.
#[test]
fn a_terms_names_are_all_found() {
    let mut s = Store::new();
    let core = core_sample(&mut s);
    let whole = sample(&mut s);
    let whole = s.app(whole, core);
    for i in 0..node::NEAR_LISTS {
        s.list(&[i, i]);
    }
    let far = s.constant("far", &[2]);
    let whole = s.app(whole, far);
    let (mut seen, mut names) = (vec![], vec![]);
    let mut enter = |id: Id| {
        let new = !seen.contains(&id);
        seen.push(id);
        new
    };
    s.names_in(whole, &mut enter, &mut |name| names.push(name.to_string()));
    names.sort();
    names.dedup();
    // not `v`, which is a variable
    assert_eq!(names, ["Eq", "Nat", "Nat.succ", "Point", "far", "x"]);
}

#[test]
fn lineages_say_what_ids_keep_their_meaning() {
    let made = |s: &mut Store, n: &str| {
        let (f, n) = (s.constant("f", &[]), s.nat(n));
        s.app(f, n)
    };
    let mut lib = Store::new();
    lib.constant("Nat", &[]);
    let lib = Arc::new(lib);
    let mut a = Store::over_sealed(lib.clone());
    made(&mut a, "1");
    let mut b = Store::over_sealed(lib.clone());
    made(&mut b, "2");
    made(&mut b, "3");
    let (la, lb) = (a.lineage(), b.lineage());
    assert_eq!(la.len(), 2);
    // two declarations over one library share the library's ids only
    assert_eq!(kept(&la, &lb), lib.counts());
    assert!(!keeps_all(&la, &lb) && keeps_all(&lib.lineage(), &lb));
    // the same store, grown, keeps all it has
    let before = a.lineage();
    let new = made(&mut a, "4");
    let mut refreshed = before.clone();
    assert!(!b.catch_up(&mut refreshed));
    assert_eq!(refreshed, before);
    assert!(a.catch_up(&mut refreshed));
    assert_eq!(refreshed, a.lineage());
    assert_eq!(kept(&before, &a.lineage()), a.counts());
    assert!(keeps_all(&before, &a.lineage()));
    assert!(!new.reach().within(before[1].counts) && new.reach().within(a.counts()));
    // a library that grew after a declaration over it was let go keeps
    // only what the declaration saw of it
    let counts = |n| Counts {
        places: n,
        names: n,
        lists: n,
    };
    let layer = |serial, n| Layer {
        serial,
        counts: counts(n),
    };
    let (seen, grown) = ([layer(7, 5), layer(8, 9)], [layer(7, 6)]);
    assert_eq!(kept(&seen, &grown), counts(5));
    assert!(!keeps_all(&seen, &grown) && keeps_all(&[], &grown));
    assert_eq!(kept(&a.lineage(), &a.lineage()), a.counts());
    // unrelated stores share nothing
    assert_eq!(kept(&Store::new().lineage(), &la), Counts::default());
}

/// A leaf names what a store has as a node does.
#[test]
fn a_leaf_reaches_its_name_and_its_list() {
    let mut s = Store::new();
    let before = s.counts();
    let c = s.constant("c", &[1]);
    let long = s.nat("00");
    let x = s.sym("x");
    let x = s.var(x);
    for id in [c, long, x] {
        assert!(id.is_leaf() && !id.reach().within(before));
        assert!(id.reach().within(s.counts()));
    }
    for id in [s.nat("12"), s.sort(3), s.bound(4), s.hole(5)] {
        assert_eq!(id.reach(), Counts::default());
    }
}

#[test]
fn ordinary_levels_keep_their_id_across_layers_and_reload() {
    let mut base = Store::new();
    let other = base.list(&[2]);
    let mut child = Store::over_sealed(base.seal());
    let ordinary = child.list(&[1]);
    assert_ne!(ordinary, other);
    let mut joined = Store::over_sealed(child.seal());
    assert_eq!(joined.list(&[1]), ordinary);
    let mut read = Store::read(&joined.write()).unwrap();
    assert_eq!(read.list(&[1]), ordinary);
    assert_eq!(read.items(other), &[2]);
    assert_eq!(read.items(ordinary), &[1]);
}

#[test]
fn stores_layer_over_sealed_stores() {
    let mut lib = Store::new();
    let nat = lib.constant("Nat", &[]);
    let lib = Store::read(&lib.write()).unwrap();
    let mut program = Store::over_sealed(Arc::new(lib));
    let a = sample(&mut program);
    assert_eq!(program.constant("Nat", &[]), nat);
    let program = Arc::new(program);
    let mut decl = Store::over_sealed(program.clone());
    // what either layer below holds keeps its id
    assert_eq!(sample(&mut decl), a);
    assert_eq!(decl.constant("Nat", &[]), nat);
    assert_eq!(decl.counts(), program.counts());
    let x = decl.app(a, nat);
    assert_eq!(x.place(), Some(program.counts().places));
    assert_eq!(decl.view(a), program.view(a));
    // the whole chain writes as one store
    let mut flat = Store::new();
    flat.constant("Nat", &[]);
    let a = sample(&mut flat);
    flat.app(a, nat);
    assert_eq!(decl.write(), flat.write());
}

/// The words of the nodes of a file with these names and lists, and none of
/// its own.
fn file(names: &[&str], lists: &[&[u32]], words: &[u32]) -> Vec<u8> {
    let mut s = Store::new();
    names.iter().for_each(|name| _ = s.sym(name));
    lists.iter().for_each(|list| _ = s.list(list));
    let mut file = s.write();
    file[16..20].copy_from_slice(&(words.len() as u32).to_le_bytes());
    file.extend(words.iter().flat_map(|w| w.to_le_bytes()));
    file.resize(file.len().next_multiple_of(16), 0);
    file
}

#[test]
fn a_node_has_the_form_the_store_writes() {
    let id = |kind: u32, rest: u32| rest << 4 | kind;
    let (sort, bound) = (id(tag::SORT, 0), id(tag::BOUND, 0));
    let refused = |words: &[u32]| {
        let names = ["x", "00", "7", "12a"];
        Store::read(&file(&names, &[&[], &[sort], &[id(tag::LAM, 0)]], words)).err()
    };
    // `lam (sort 0) (bound 0)`
    let lam = [tag::LAM, sort, bound, 0];
    assert_eq!(refused(&lam), None);
    let form = Some("a node is not in the form that the store writes".to_string());
    let range = Some("a node's operand is out of range".to_string());
    let padding = Some("a node's padding is not zero".to_string());
    let shape = Some("a node has an unknown tag or is cut short".to_string());
    let call = |n: u32| tag::APP | n << 4;
    for (words, why) in [
        // no arguments, a call as the function, a count that fits in the tag
        (vec![call(0), bound], &form),
        (
            vec![call(1), bound, sort, 0, call(1), id(tag::APP, 0), sort, 0],
            &form,
        ),
        (vec![call(255), 1, bound, sort], &form),
        (vec![call(2), bound, sort, sort], &None),
        // a constant that fits in an id
        (vec![tag::FAR_CONSTANT, 0, 0, 0], &form),
        // names, lists and nodes that are not there
        (vec![tag::NOW, 0, 4, 0], &range),
        (
            vec![tag::LAM, id(tag::CONSTANT, 3 << 8 | 3), bound, 0],
            &range,
        ),
        (
            vec![tag::LAM, id(tag::CONSTANT, 3 << 8 | 2), bound, 0],
            &None,
        ),
        (vec![tag::LAM, id(tag::LAM, 0), bound, 0], &range),
        // a place in the middle of a node that reads as one, and one of
        // another kind
        (
            [&lam[..], &[call(2), bound, id(tag::LAM, 0), sort]].concat(),
            &None,
        ),
        (
            [
                &lam[..],
                &[call(2), bound, id(tag::LAM, 0), sort],
                &[tag::PI, id(tag::LAM, 3), sort, 0],
            ]
            .concat(),
            &range,
        ),
        (
            vec![call(1), bound, sort, 0, tag::LAM, id(tag::PI, 0), sort, 0],
            &range,
        ),
        (
            vec![call(1), bound, sort, 0, tag::LAM, id(tag::APP, 0), sort, 0],
            &None,
        ),
        // numerals: small ones as numbers, and only digits
        (vec![tag::LAM, id(tag::NAT, 3), sort, 0], &None),
        (vec![tag::LAM, id(tag::NAT, 2 * 2 + 1), sort, 0], &range),
        (vec![tag::LAM, id(tag::NAT, 2 * 3 + 1), sort, 0], &range),
        // a kind that no term has
        (vec![tag::LAM, id(6, 0), sort, 0], &range),
        // a shape where a term is due, a term for a shape, a part made later
        (
            vec![
                tag::SHAPE_SCALAR,
                sort,
                tag::LAM,
                id(tag::SHAPE, 0),
                sort,
                0,
            ],
            &range,
        ),
        (vec![tag::RECORD, sort, 0, 0], &range),
        (
            vec![
                tag::SHAPE_SCALAR,
                sort,
                tag::RECORD,
                id(tag::SHAPE, 0),
                2,
                0,
            ],
            &range,
        ),
        (
            vec![
                tag::SHAPE_SCALAR,
                sort,
                tag::RECORD,
                id(tag::SHAPE, 0),
                1,
                0,
            ],
            &None,
        ),
        // a boolean that is not 0 or 1, and a match without a type
        (vec![tag::IS_BOOL, sort, 2, 0], &range),
        (
            vec![
                tag::SHAPE_SCALAR,
                sort,
                tag::CASES,
                id(tag::SHAPE, 0),
                sort,
                0,
            ],
            &form,
        ),
        (
            vec![
                tag::SHAPE_SCALAR,
                sort,
                tag::CASES,
                id(tag::SHAPE, 0),
                sort,
                1,
            ],
            &None,
        ),
        // what isn't an operand, and a note of what the term holds
        (vec![tag::LAM, sort, bound, 1], &padding),
        (vec![tag::LAM | 1 << 12, sort, bound, 0], &padding),
        // a variable in scope
        (
            vec![tag::LOCAL, 0, sort, 0],
            &Some("a variable in scope is in the file".into()),
        ),
        // no such tag, and words that end too soon
        (vec![tag::LAM | 1 << 4, sort, bound, 0], &shape),
        (vec![call(4), bound, sort, sort], &shape),
        (vec![call(255), u32::MAX, sort, sort], &shape),
        // a term twice
        (
            [lam, lam].concat(),
            &Some("the store holds a term twice".into()),
        ),
    ] {
        assert_eq!(&refused(&words), why, "{words:x?}");
    }
}

/// Every byte of a file counts: changed, the file is refused or gives a
/// store that writes the change.
#[test]
fn damage_is_refused_or_another_store() {
    let mut s = Store::new();
    sample(&mut s);
    core_sample(&mut s);
    s.nat("007");
    let good = s.write();
    let mut accepted = 0;
    for at in 0..good.len() {
        for change in [1, 0x10, 0x80, 0xff] {
            let mut bad = good.clone();
            bad[at] ^= change;
            if let Ok(back) = Store::read(&bad) {
                assert_eq!(back.write(), bad, "byte {at}");
                accepted += 1;
            }
        }
    }
    // such as another letter in a name
    assert!(accepted > 0);
    for cut in 0..good.len() {
        assert!(Store::read(&good[..cut]).is_err(), "cut at {cut}");
    }
    assert!(Store::read(&[&good[..], &[0; 16]].concat()).is_err());
    let twice = file(&["a", "b"], &[], &[]);
    let at = twice.iter().position(|b| *b == b'b').unwrap();
    let mut bad = twice.clone();
    bad[at] = b'a';
    assert!(Store::read(&twice).is_ok() && Store::read(&bad).is_err());
}

#[test]
fn copies_a_declarations_terms_into_the_program() {
    let mut lib = Store::new();
    let shared = sample(&mut lib);
    let lib = Arc::new(lib);
    let mut program = Store::over_sealed(lib.clone());
    // the program already holds something of its own
    let other = program.constant("Other", &[2]);
    let mut decl = Store::over_sealed(lib.clone());
    let nat = decl.constant("Nat", &[]);
    let own = decl.constant("Own", &[3, 4]);
    let pair = decl.app(own, shared);
    let long = decl.nat("00");
    let twice = decl.call(pair, &[pair, long]);
    let mut c = Copying::new(&decl, &program);
    let before = program.len();
    assert_eq!(program.copy(&decl, nat, &mut c), nat);
    assert_eq!(program.copy(&decl, shared, &mut c), shared);
    let t = program.copy(&decl, twice, &mut c);
    // shared parts made once, the base's kept
    assert_eq!(program.len(), before + 2);
    let (f, args) = program.spine(t);
    let long = program.nat("00");
    assert_eq!(args[..], [shared, program.call(f, &[shared]), long]);
    let View::Constant { name, levels } = program.view(f) else {
        panic!()
    };
    assert_eq!(program.name(name), "Own");
    assert_eq!(program.items(levels), [3, 4]);
    assert_ne!(f, other);
    // copying again gives the same ids
    assert_eq!(program.copy(&decl, twice, &mut c), t);
    let mut c2 = Copying::new(&decl, &program);
    assert_eq!(program.copy(&decl, twice, &mut c2), t);
}

#[test]
fn symbolic_levels_normalize_substitute_and_survive_copying() {
    let mut s = Store::new();
    let p = s.level_param(0).unwrap();
    let q = s.level_param(1).unwrap();
    assert_eq!(s.level_max(1, p), Ok(p));
    let next = s.level_succ(p).unwrap();
    let both = s.level_max(q, next).unwrap();
    assert_eq!(s.level_max(both, p), Ok(both));
    assert_eq!(s.level_max(next, q), Ok(both));
    assert!(s.level_le(2, both));
    assert!(!s.level_le(3, both));
    assert!(!s.level_le(both, q));
    let args = s.list(&[3, 2]);
    assert_eq!(s.level_at(both, args), Ok(4));
    let args = s.list(&[q, p]);
    let swapped = s.level_at(both, args).unwrap();
    assert_ne!(swapped, both);
    let f = s.constant("f", &[both, p]);
    let t = s.lam(s.sort(next), f);
    let bytes = s.write();
    let s = Store::read(&bytes).unwrap();
    let mut other = Store::new();
    other.list(&[91, 92]);
    let mut copying = Copying::new(&s, &other);
    let copied = other.copy(&s, t, &mut copying);
    let mut back = Copying::new(&other, &s);
    let mut original = s;
    assert_eq!(original.copy(&other, copied, &mut back), t);
    let mut old = bytes;
    old[20..24].fill(0);
    assert!(Store::read(&old).is_err());
}

#[test]
fn a_damaged_offset_cannot_expand_to_a_million_successors() {
    let mut s = Store::new();
    let i = s.list(&[0, 0, 1 << 20]);
    let bad = levels::OPEN + i.0;
    let _ = s.lam(s.sort(bad), s.bound(0));
    assert!(Store::read(&s.write()).is_err());
}
