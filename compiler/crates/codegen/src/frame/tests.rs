use super::Step::*;
use super::*;

const LINK: Shape = Shape { size: 8, align: 8 };

fn bytes(size: u32) -> Shape {
    Shape { size, align: 1 }
}

/// Slot 0 is the link, and value 0 a parameter.
fn function(slots: &[Shape], values: &[u32], steps: Vec<Step>) -> Function {
    Function {
        steps,
        values: values.to_vec(),
        slots: [&[LINK], slots].concat(),
        link: 0,
        params: vec![0],
    }
}

fn wait(def: Option<Value>) -> Step {
    Call {
        def,
        uses: vec![],
        waits: true,
    }
}

fn store(slot: Slot, value: Value) -> Step {
    Store { slot, at: 0, value }
}

fn load(def: Value, slot: Slot) -> Step {
    Load { def, slot, at: 0 }
}

fn why(f: &Function, frame: &Frame) -> Reason {
    check(f, frame).unwrap_err().why
}

/// The example of the RFC: `request` and `reply`, each lent to a call that
/// waits, share their bytes, and the second wait keeps less.
#[test]
fn two_buffers_share_their_bytes() {
    let (count, request, reply) = (1, 2, 3);
    let lent = |s, waits| {
        [
            Lend(s),
            Call {
                def: None,
                uses: vec![],
                waits,
            },
            Unlend(s),
        ]
    };
    let mut steps = vec![store(count, 0), Begin(request)];
    steps.extend(lent(request, true));
    steps.extend(lent(request, false));
    steps.push(Begin(reply));
    steps.extend(lent(reply, false));
    steps.extend(lent(reply, true));
    steps.extend([load(1, count), Return { uses: vec![1] }]);
    let f = function(&[bytes(4), bytes(2048), bytes(1024)], &[4, 4], steps);
    let frame = place(&f);
    assert_eq!(check(&f, &frame), Ok(()));
    assert_eq!(frame.offsets, [0, 8, 12, 12]);
    assert_eq!(frame.extents, [2060, 1036]);
}

/// No wait has both `a` and `b` after it, but the write of `b` would destroy
/// `a`.
#[test]
fn a_write_between_two_waits_keeps_them_apart() {
    let (a, b) = (1, 2);
    let steps = vec![
        store(a, 0),
        wait(Some(1)),
        store(b, 1),
        load(2, a),
        Call {
            def: None,
            uses: vec![2],
            waits: true,
        },
        load(3, b),
        Return { uses: vec![3] },
    ];
    let f = function(&[bytes(4), bytes(4)], &[4; 4], steps);
    let mut frame = place(&f);
    assert_eq!(check(&f, &frame), Ok(()));
    frame.offsets[2] = frame.offsets[1];
    assert_eq!(why(&f, &frame), Reason::Overlap(b, a));
}

/// `key` isn't read after `tag` is written, but the last plain call writes it.
#[test]
fn a_plain_call_may_write_what_is_lent() {
    let (key, tag) = (1, 2);
    let steps = vec![
        store(key, 0),
        load(1, key),
        store(tag, 1),
        Lend(key),
        Call {
            def: None,
            uses: vec![],
            waits: false,
        },
        Unlend(key),
        wait(None),
        load(2, tag),
        Return { uses: vec![2] },
    ];
    let f = function(&[bytes(4), bytes(4)], &[4; 3], steps);
    let mut frame = place(&f);
    assert_eq!(check(&f, &frame), Ok(()));
    frame.offsets[1] = frame.offsets[2];
    assert_eq!(why(&f, &frame), Reason::Overlap(key, tag));
}

/// An argument and the result of one call, neither read afterwards.
#[test]
fn two_loans_of_one_call_are_apart() {
    let steps = vec![
        Begin(1),
        Lend(1),
        Begin(2),
        Lend(2),
        wait(None),
        Return { uses: vec![] },
    ];
    let f = function(&[bytes(40), bytes(40)], &[1], steps);
    let mut frame = place(&f);
    assert_eq!(check(&f, &frame), Ok(()));
    frame.offsets[2] = frame.offsets[1];
    assert_eq!(why(&f, &frame), Reason::Overlap(1, 2));
}

#[test]
fn a_value_in_a_register_is_lost_at_a_wait_alone() {
    let call = |waits| {
        let steps = vec![
            Call {
                def: None,
                uses: vec![],
                waits,
            },
            Return { uses: vec![0] },
        ];
        function(&[], &[8], steps)
    };
    assert_eq!(check(&call(false), &place(&call(false))), Ok(()));
    assert_eq!(why(&call(true), &place(&call(true))), Reason::LostValue(0));
}

/// A slot that only one path writes.
#[test]
fn a_slot_is_written_on_every_path() {
    let steps = vec![
        Jump {
            uses: vec![0],
            targets: vec![1, 2],
        },
        store(1, 0),
        load(1, 1),
        Return { uses: vec![1] },
    ];
    let f = function(&[bytes(4)], &[4; 2], steps);
    assert_eq!(why(&f, &place(&f)), Reason::Unset(1));
}

/// Around a loop, what the next round reads stays apart from what this one
/// writes.
#[test]
fn a_loop_keeps_what_its_next_round_reads() {
    let (sum, item) = (1, 2);
    let steps = vec![
        store(sum, 0),
        wait(Some(1)),
        store(item, 1),
        wait(Some(2)),
        load(3, item),
        load(4, sum),
        Compute {
            def: Some(5),
            uses: vec![2, 3, 4],
        },
        store(sum, 5),
        Jump {
            uses: vec![2],
            targets: vec![1, 9],
        },
        load(6, sum),
        Return { uses: vec![6] },
    ];
    let f = function(&[bytes(8), bytes(8)], &[8; 7], steps);
    let mut frame = place(&f);
    assert_eq!(check(&f, &frame), Ok(()));
    // The first wait needs `sum` alone.
    assert_eq!(frame.extents, [16, 24]);
    // A claim that forgets `sum` in the loop is found.
    let good = frame.clone();
    frame.claims[1].slots = vec![0];
    assert_eq!(why(&f, &frame), Reason::UnclaimedSlot(sum));
    frame = good;
    frame.extents[1] -= 1;
    assert_eq!(why(&f, &frame), Reason::PastExtent(item));
}

#[test]
fn the_link_and_alignment() {
    let steps = vec![
        store(1, 0),
        wait(None),
        load(1, 1),
        Return { uses: vec![1] },
    ];
    let f = function(
        &[Shape {
            size: 16,
            align: 16,
        }],
        &[16; 2],
        steps,
    );
    let mut frame = place(&f);
    assert_eq!(check(&f, &frame), Ok(()));
    assert_eq!(frame.offsets, [0, 16]);
    frame.offsets[1] = 8;
    assert_eq!(why(&f, &frame), Reason::Misaligned(1));
    frame.offsets[1] = 0;
    assert_eq!(why(&f, &frame), Reason::Overlap(1, 0));
    frame.offsets = vec![32, 0];
    assert_eq!(why(&f, &frame), Reason::LinkMoved);
}
