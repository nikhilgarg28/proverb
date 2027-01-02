//! The same checked source program runs under both representation
//! policies, with and without optimization, on each native backend.
#[path = "common/source.rs"]
mod source;

fn assert_source_returns_42(text: &str) {
    source::compare(text, "returns 42", false);
}

#[test]
fn named_derive_arguments_select_distinct_methods_for_identical_fields() {
    source::compare(
        include_str!("source-runs/macro-derive-options.prvb"),
        "returns 43",
        false,
    );
}

#[test]
fn assignment_in_the_macro_loop_repeats_the_callers_effects() {
    source::compare(
        include_str!("source-runs/macro-loop.prvb"),
        "returns 43",
        false,
    );
}

#[test]
fn generic_macro_helpers_place_the_type_obtained_by_each_call() {
    source::compare(
        include_str!("source-runs/macro-generic-helpers.prvb"),
        "returns 43",
        false,
    );
}

#[test]
fn generated_methods_keep_proofs_and_use_the_traits_default_methods() {
    let empty = include_str!("source-runs/macro-trait-empty.prvb");
    let decision = include_str!("source-runs/macro-trait-default.prvb");
    for program in [empty, decision] {
        source::compare(program, "returns 43", false);
    }
    assert_eq!(
        first_code(&empty.replace("return true", "return false")),
        "P0312"
    );
    // The same proof no longer establishes equality for every pair.
    let with_field = empty
        .replace("struct Empty {}", "struct Empty { x: u32 }")
        .replace("Empty {}", "Empty { x: 1u32 }");
    assert_eq!(first_code(&with_field), "P0312");
}

#[test]
fn generated_methods_use_only_the_implementation_returned_by_the_producer() {
    let choice = include_str!("source-runs/macro-trait-computed.prvb");
    source::compare(choice, "returns 43", false);
    let empty = include_str!("source-runs/macro-trait-empty.prvb").replace(
        "    `impl PartialEq",
        "    let _count = s.fields.len();\n    `impl PartialEq",
    );
    source::compare(&empty, "returns 43", false);
    assert_eq!(
        first_code(&empty.replace("return true", "return false")),
        "P0312"
    );
}

#[test]
fn generated_methods_borrow_the_captured_fields_of_both_receivers() {
    source::compare(
        include_str!("source-runs/macro-trait-fields.prvb"),
        "returns 43",
        false,
    );
}

#[test]
fn a_large_move_lent_twice_keeps_the_callers_value() {
    assert_source_returns_42(include_str!("source-runs/large-move-same-twice.prvb"));
}

#[test]
fn a_large_result_assigned_to_its_own_argument_keeps_a_temporary() {
    assert_source_returns_42(include_str!("source-runs/large-move-self-assign.prvb"));
}

#[test]
fn a_large_result_assigned_to_its_own_argument_in_a_loop_keeps_a_temporary() {
    assert_source_returns_42(include_str!("source-runs/large-move-in-loop.prvb"));
}

#[test]
fn a_large_result_assigned_to_its_own_argument_on_one_path_keeps_a_temporary() {
    assert_source_returns_42(include_str!("source-runs/large-move-one-path.prvb"));
}

#[test]
fn a_large_field_moved_out_is_copied_before_the_call() {
    assert_source_returns_42(include_str!("source-runs/large-move-field.prvb"));
}

#[test]
fn a_large_element_moved_out_is_copied_before_the_call() {
    assert_source_returns_42(include_str!("source-runs/large-move-element.prvb"));
}

#[test]
fn a_large_enum_payload_is_copied_into_a_fresh_local_before_the_call() {
    assert_source_returns_42(include_str!("source-runs/large-move-enum-payload.prvb"));
}

#[test]
fn a_large_result_assigned_to_a_borrowed_argument_keeps_a_temporary() {
    assert_source_returns_42(include_str!(
        "source-runs/large-move-borrowed-destination.prvb"
    ));
}

#[test]
fn a_large_result_assigned_to_a_field_keeps_a_temporary() {
    assert_source_returns_42(include_str!(
        "source-runs/large-move-field-destination.prvb"
    ));
}

#[test]
fn standard_clone_for_a_primitive_is_in_the_prelude() {
    source::compare(
        "fn main() -> u32 {
    let x: u32 = 5;
    x.clone()
}",
        "returns 5",
        false,
    );
}

#[test]
fn an_array_of_length_zero_can_be_written_as_a_repetition() {
    assert_source_returns_42(include_str!("source-runs/repeat-zero-times.prvb"));
}

#[test]
fn standard_clone_preserves_variants_and_clones_their_payloads() {
    assert_source_returns_42(include_str!("source-runs/std-clone.prvb"));
}

#[test]
fn some_results_and_locals_supply_any_witnesses() {
    assert_source_returns_42(include_str!("source-runs/some-into-any.prvb"));
}

#[test]
fn some_pointer_rehidden_in_any() {
    assert_source_returns_42(include_str!("source-runs/some-pointer.prvb"));
}

#[test]
fn trait_value_dispatch_survives_vector_growth() {
    assert_source_returns_42(include_str!("source-runs/any-vec.prvb"));
}

#[test]
fn trait_value_with_a_generic_struct_payload() {
    assert_source_returns_42(include_str!("source-runs/any-packet.prvb"));
}

#[test]
fn trait_value_dispatch_reads_the_packaged_word() {
    assert_source_returns_42(include_str!("source-runs/any-payload.prvb"));
}

#[test]
fn trait_value_with_closed_generic_witnesses() {
    assert_source_returns_42(include_str!("source-runs/any-closed.prvb"));
}

#[test]
fn trait_value_dispatch_survives_borrowing_and_moving() {
    assert_source_returns_42(include_str!("source-runs/any-dispatch.prvb"));
}

#[test]
fn a_type_with_no_runtime_value_chooses_an_implementation() {
    assert_source_returns_42(include_str!("source-runs/erased-type-arguments.prvb"));
}

#[test]
fn a_generic_conversion_restores_a_proof_and_returns_the_original_word() {
    assert_source_returns_42(concat!(
        include_str!("../../elab/tests/representation.prvb"),
        include_str!("representation-main.prvb"),
    ));
}

#[test]
fn a_box_conversion_restores_a_proof_after_checking_the_layout() {
    assert_source_returns_42(concat!(
        include_str!("../../elab/tests/representation.prvb"),
        include_str!("representation-box.prvb"),
    ));
}

#[test]
fn an_enum_s_own_drop_takes_its_payload() {
    assert_source_returns_42(include_str!("source-runs/drop-of-an-enum.prvb"));
}

#[test]
fn what_a_drop_gives_is_found_at_each_way_out() {
    assert_source_returns_42(include_str!("source-runs/drop-gives.prvb"));
}

#[test]
fn vectors_and_boxes_are_dropped() {
    assert_source_returns_42(include_str!("source-runs/dropped-vectors.prvb"));
}

#[test]
fn a_using_block_drops_what_it_declares_under_its_permission() {
    assert_source_returns_42(include_str!("source-runs/drops-inside-using.prvb"));
}

#[test]
fn a_value_is_dropped_early() {
    assert_source_returns_42(include_str!("source-runs/drop-early.prvb"));
}

#[test]
fn split_loop_exits_drop_a_value_once_before_the_join() {
    assert_source_returns_42(include_str!("source-runs/loop-exit-drop.prvb"));
}

#[test]
fn derived_drops_borrow_what_their_parts_need() {
    assert_source_returns_42(include_str!("source-runs/drop-with-permissions.prvb"));
}

#[test]
fn each_part_of_a_tuple_is_dropped_once() {
    assert_source_returns_42(include_str!("source-runs/tuple-parts-dropped-once.prvb"));
}

#[test]
fn word_codecs_keep_nan_payloads_and_negative_zero() {
    assert_source_returns_42(include_str!("source-runs/word-codecs.prvb"));
}

#[test]
fn two_readers_rejoin_before_the_cell_changes_type() {
    assert_source_returns_42(include_str!("source-runs/half-reads.prvb"));
}

#[test]
fn a_claim_lends_a_cell_beside_a_field_of_its_own() {
    assert_source_returns_42(include_str!("source-runs/claim-own-wrapper.prvb"));
}

#[test]
fn a_snapshot_type_names_the_implementation_of_a_parameter_s_bound() {
    assert_source_returns_42(include_str!(
        "source-runs/dictionary-in-a-snapshot-type.prvb"
    ));
}

#[test]
fn main_acts_on_the_thread_it_runs_on() {
    assert_source_returns_42(include_str!("source-runs/entry-thread.prvb"));
}

#[test]
fn part_of_a_block_is_a_cell_and_the_whole_goes_back() {
    assert_source_returns_42(include_str!("source-runs/split-bytes.prvb"));
}

#[test]
fn an_arena_lends_from_its_first_page_and_from_later_ones() {
    assert_source_returns_42(include_str!("source-runs/arena-loans.prvb"));
}

#[test]
fn lists_grow_in_an_arena_and_in_an_arena_inside_it() {
    assert_source_returns_42(include_str!("source-runs/arena-vec.prvb"));
}

#[test]
fn both_sides_of_a_merged_permission_are_one_arena() {
    assert_source_returns_42(include_str!("source-runs/merged-sides.prvb"));
}

#[test]
fn atomic_steps_wrap_around_and_go_by_the_sign() {
    assert_source_returns_42(include_str!("source-runs/atomic-steps.prvb"));
}

#[test]
fn a_cell_changes_behind_a_shared_borrow() {
    assert_source_returns_42(include_str!("source-runs/cell-fields.prvb"));
}

#[test]
fn a_cell_lent_in_a_tuple_to_generic_code_is_changed_itself() {
    assert_source_returns_42(include_str!("source-runs/cells-lent-in-a-tuple.prvb"));
}

#[test]
fn a_member_called_through_a_bound_gets_lent_cells_at_their_places() {
    assert_source_returns_42(include_str!("source-runs/cells-lent-to-a-member.prvb"));
}

#[test]
fn a_cell_holds_a_tuple_or_nothing() {
    assert_source_returns_42(include_str!("source-runs/cell-of-a-tuple.prvb"));
}

#[test]
fn a_claim_to_a_cell_becomes_its_right_again() {
    assert_source_returns_42(include_str!("source-runs/cell-claim.prvb"));
}

#[test]
fn the_last_owner_gets_the_value_and_the_last_handle_frees_the_block() {
    assert_source_returns_42(include_str!("source-runs/arc-owners.prvb"));
}

#[test]
fn two_owners_change_one_number() {
    assert_source_returns_42(include_str!("source-runs/arc-of-atomic.prvb"));
}

#[test]
fn an_arena_takes_its_pages_from_any_allocator_and_uses_them_again() {
    assert_source_returns_42(include_str!("source-runs/arena-pages.prvb"));
}

#[test]
fn an_index_written_as_a_term_is_the_index_it_names() {
    let text = include_str!("source-runs/written-index-terms.prvb");
    assert_source_returns_42(text);
    // in the binding's type, the first call and the second: another origin
    let term = "home()\n";
    let first = text.find("let named").unwrap();
    assert_eq!(text[first..].matches(term).count(), 3);
    for (nth, says) in [
        (0, "no local of type `Claim<"),
        (1, "no local of type `Claim<"),
        (2, "the argument for f has another type"),
    ] {
        let (at, _) = text[first..].match_indices(term).nth(nth).unwrap();
        let (before, after) = text.split_at(first + at);
        let other = format!("{before}away(){}", &after["home()".len()..]);
        let error = proverb_testkit::checked::with_program(
            &other,
            proverb_target::Target::host(),
            |_, _| (),
        )
        .unwrap_err();
        assert!(error.contains(says), "{nth}: {error}");
    }
}

#[test]
fn a_page_comes_back_from_an_arena_as_the_block_it_was() {
    let text = include_str!("source-runs/block-returns.prvb");
    assert_source_returns_42(text);
    let instead = |old: &str, new: &str| {
        assert_eq!(text.matches(old).count(), 1, "{old}");
        proverb_testkit::checked::with_program(
            &text.replace(old, new),
            proverb_target::Target::host(),
            |_, _| (),
        )
    };
    // the call that starts the arena names the block's alignment and source,
    // or passes the block
    let adopt = "Raw<a, 64>::adopt<16, {POOL}>(p)";
    instead(adopt, "Raw::adopt(p) # {f: f}").unwrap();
    let error = instead(adopt, "Raw::adopt(p)").unwrap_err();
    assert!(error.contains("an undetermined key"), "{error}");
    // nothing says that the block is aligned to 16
    let of = "Bytes::block_align(snap!(raw.bytes));";
    let error = instead(of, "16;").unwrap_err();
    assert!(error.contains("no fact in scope proves"), "{error}");
}

#[test]
fn an_arena_ends_only_after_it_said_that_nothing_is_lent() {
    let text = include_str!("source-runs/arena-loans.prvb");
    let asks = "            if !arena.is_unused() {\n                abort()\n            }\n";
    assert_eq!(text.matches(asks).count(), 1);
    let error = proverb_testkit::checked::with_program(
        &text.replace(asks, ""),
        proverb_target::Target::host(),
        |_, _| (),
    )
    .unwrap_err();
    assert!(error.contains("elab.hole"), "{error}");
}

/// The Heap's books account for all live memory (`corp.trait`), so no proof
/// exchanges the claim to a full cell for one to nothing, which would leak
/// the cell and a linear value in it.
#[test]
fn a_claim_to_a_heap_cell_is_not_exchanged_for_nothing() {
    let text = include_str!("source-runs/heap-exchange.prvb");
    assert_source_returns_42(text);
    let nothing = "<HeapStake as Charter>::empty()";
    let edit = |text: &str, old: &str, new: &str| {
        assert_eq!(text.matches(old).count(), 1, "{old}");
        text.replace(old, new)
    };
    let lost = edit(
        text,
        "exchanges<Heap>(x, x)",
        &format!("exchanges<Heap>(x, {nothing})"),
    );
    let lost = edit(
        &lost,
        "x,\n        x,\n",
        &format!("x,\n        {nothing},\n"),
    );
    let check = |proof: &str| {
        proverb_testkit::checked::with_program(
            &edit(&lost, "        | h,", &format!("        | {proof},")),
            proverb_target::Target::host(),
            |_, _| (),
        )
    };
    let error = check("_").unwrap_err();
    assert!(error.contains("no fact in scope proves"), "{error}");
    // that books hold with a claim missing is no law of a Corp
    let error = check("<Heap as Corp>::books_drop(v, rest, x, h)").unwrap_err();
    assert!(error.contains("books_drop"), "{error}");
}

/// std proves that the Heap's books do not hold with the claim to a full cell
/// missing, so no exchange gives nothing for one.
#[test]
fn the_heap_accounts_for_every_full_cell() {
    assert_source_returns_42(include_str!("source-runs/heap-cell-always-claimed.prvb"));
}

#[test]
fn an_implementation_names_the_indices_its_type_fixes() {
    let text = include_str!("../../elab/tests/implementation-indices.prvb");
    assert_source_returns_42(text);
    let of = |j: &str| {
        format!(
            "{text}\nlogic fn ids<k: Nat, j: Nat>() -> \
             @(<X<k> as Named>::id() === <X<{j}> as Named>::id()) {{ _ }}\n"
        )
    };
    let check = |text: &str| {
        proverb_testkit::checked::with_program(text, proverb_target::Target::host(), |_, _| ())
    };
    check(&of("k")).unwrap();
    let error = check(&of("j")).unwrap_err();
    assert!(error.contains("no fact in scope proves"), "{error}");
}

#[test]
fn logical_structs_are_read_built_and_compared() {
    let text = include_str!("../../elab/tests/logical-structs.prvb");
    assert_source_returns_42(text);
    // without the equation of one field's data, the structs may differ
    let equation = "    m: @(s.m === t.m),\n";
    assert_eq!(text.matches(equation).count(), 1);
    let error = proverb_testkit::checked::with_program(
        &text.replace(equation, ""),
        proverb_target::Target::host(),
        |_, _| (),
    )
    .unwrap_err();
    assert!(error.contains("no fact in scope proves"), "{error}");
}

#[test]
fn a_constant_is_rewritten_beside_a_result_whose_type_names_it() {
    assert_source_returns_42(include_str!("../../elab/tests/rewritten-constant.prvb"));
}

#[test]
fn a_block_goes_back_to_the_arena_that_lent_it() {
    let text = r#"
use foundation::mem::{is_pow2, pow2_is_pow2};
use std::alloc::Allocator;
use std::arena::{Arena, ArenaKey};
use std::perm::Heap;

fn lend_and_return<k: ArenaKey, j: ArenaKey>(one: &mut Arena<k, Malloc>, two: &mut Arena<j, Malloc>)
    needs(&Heap)
{
    let power: @(is_pow2(4)) = pow2_is_pow2(2);
    match one.alloc(8, 4) {
        Some((_a, _n, raw, _h)) => one.free(raw),
        None => {},
    }
}
fn main() {}
"#;
    let check = |text: &str| {
        proverb_testkit::checked::with_program(text, proverb_target::Target::host(), |_, _| ())
    };
    check(text).unwrap();
    let error = check(&text.replace("one.free(raw)", "two.free(raw)")).unwrap_err();
    assert!(error.contains("elab.hole"), "{error}");
}

#[test]
fn a_receipt_must_agree_with_the_returned_bytes_on_alignment() {
    let source = r#"
use foundation::mem::Loc;
use std::alloc::Raw;
use std::heap::{Bytes, Receipt};

fn pack<a: Loc, n: Nat>(ptr: Ptr<u8>, bytes: Bytes<a, n>, ticket: Receipt<a, n>) -> Raw<a, n>
    needs(@(ptr.loc() === a), @(snap!(ticket).align() === snap!(bytes).block_align()))
{
    Raw { ptr, at: _, bytes, ticket, paired: _ }
}

fn main() {}
"#;
    let check = |src: &str| {
        proverb_testkit::checked::with_program(src, proverb_target::Target::host(), |_, _| ())
    };
    check(source).unwrap();
    let missing = source.replace(
        ", @(snap!(ticket).align() === snap!(bytes).block_align())",
        "",
    );
    let error = check(&missing).unwrap_err();
    assert!(error.contains("elab.hole"), "{error}");
}

#[test]
fn retagging_requires_each_of_the_five_proofs() {
    let text = include_str!("retag.prvb");
    let check = |src: &str| {
        proverb_testkit::checked::with_program(src, proverb_target::Target::host(), |_, _| ())
    };
    check(text).unwrap();
    let premises: Vec<_> = text
        .lines()
        .map(str::trim)
        .filter(|s| s.starts_with("@("))
        .collect();
    assert_eq!(premises.len(), 5);
    for premise in premises {
        let missing = text.replacen(premise, "", 1);
        let error = check(&missing).expect_err(premise);
        assert!(error.contains("elab.hole"), "{premise}: {error}");
    }
}

#[test]
fn checked_capacity_products_reject_overflow() {
    assert_source_returns_42(include_str!("source-runs/checked-product.prvb"));
}

#[test]
fn reusing_an_empty_vec_preserves_capacity_and_nan_payloads() {
    assert_source_returns_42(include_str!("source-runs/reuse-vec.prvb"));
}

#[test]
fn vec_reserve_preserves_storage_and_elements() {
    assert_source_returns_42(include_str!("source-runs/vec-reserve.prvb"));
}

#[test]
fn vec_reserve_guarantees_room_only_on_success() {
    let source = r#"
use foundation::logical::{List, len};
use std::perm::Heap;
fn check(v: &mut Vec<u32, Malloc>, additional: usize) needs(&Heap) {
    let before = snap!(v);
    let cap = v.capacity();
    prove!(cap === len(Vec::elems(before)) + Vec::room(before));
    let Ok(_) = v.reserve(additional) else { return; };
    prove!(additional <= Vec::room(snap!(v)));
    prove!(Vec::elems(snap!(v)) === Vec::elems(before));
}
fn singleton(v: &mut Vec<u32, Malloc>, x: u32, y: u32)
    needs(&Heap, @(Vec::elems(snap!(v)) === List::Cons(snap!(x), List::Nil)))
{
    let _ = v.reserve(1);
    prove!(Vec::elems(snap!(v)) === List::Cons(snap!(x), List::Nil));
}
fn main() {}
"#;
    let check = |text: &str| {
        proverb_testkit::checked::with_program(text, proverb_target::Target::host(), |_, _| ())
    };
    check(source).unwrap();
    for invalid in [
        source.replace(
            "let Ok(_) = v.reserve(additional) else { return; };",
            "let _ = v.reserve(additional);",
        ),
        source.replace(
            "prove!(Vec::elems(snap!(v)) === List::Cons(snap!(x), List::Nil));",
            "prove!(Vec::elems(snap!(v)) === List::Cons(snap!(y), List::Nil));",
        ),
    ] {
        let error = check(&invalid).unwrap_err();
        assert!(error.contains("elab.hole"), "{error}");
    }
}

#[test]
fn a_vector_is_read_written_and_extended_through_slices() {
    assert_source_returns_42(include_str!("source-runs/vec-slices.prvb"));
}

#[test]
fn a_whole_empty_run_can_change_stride_and_count() {
    proverb_testkit::checked::with_program(
        include_str!("recarve-run.prvb"),
        proverb_target::Target::host(),
        |_, _| (),
    )
    .unwrap();
}

#[test]
fn a_live_vec_cannot_be_retyped_as_empty() {
    let text = r#"
use foundation::logical::List;
use std::vec::Vec;

fn reject(v: Vec<u32, Malloc>) -> Vec<f32, Malloc>
    needs(live: @(matches!(Vec::elems(snap!(v)), List::Cons(_, _))))
{
    v.retype_empty<f32>()
}
fn main() {}
"#;
    let error =
        proverb_testkit::checked::with_program(text, proverb_target::Target::host(), |_, _| ())
            .unwrap_err();
    assert!(error.contains("elab.hole"), "{error}");
}

#[test]
fn reusing_a_box_for_a_different_type_preserves_nan_payloads() {
    assert_source_returns_42(include_str!("source-runs/refill-box.prvb"));
}

#[test]
fn a_struct_holds_itself_through_a_box() {
    assert_source_returns_42(include_str!("source-runs/linked-list.prvb"));
}

#[test]
fn refilling_a_box_moves_both_holdings_and_restores_the_destination_proof() {
    let text = concat!(
        include_str!("two-holdings.prvb"),
        r#"
use foundation::logical;
use foundation::mem::{layout_size, layout_align};
use std::boxed::Box;

fn rebox<S: Charter, K: Corp<Stake = S>, U: Charter, L: Corp<Stake = U>, x: S, y: U>(
    b: Box<Ticket<S, K, U, L, x, y>, Malloc>
) -> (r: Box<LiveWord<S, K, U, L, x, y>, Malloc>)
    needs(
        valid: @(Box::value(snap!(b)).bits.as_nat() !== 0),
        @(layout_size<Ticket<S, K, U, L, x, y>>() === layout_size<LiveWord<S, K, U, L, x, y>>()),
        @(layout_align<Ticket<S, K, U, L, x, y>>() === layout_align<LiveWord<S, K, U, L, x, y>>()),
    )
    gives(@(Box::value(snap!(r)).history === Box::value(snap!(b)).history))
{
    let old = snap!(b);
    let (input, storage) = b.into_parts();
    let before: @(snap!(input) === Box::value(old)) = _;
    let ok: @(input.bits !== 0) = logical::subst(logical::sym(before),
        |t: Snap<Ticket<S, K, U, L, x, y>>| t.bits.as_nat() !== 0, valid);

    // Keep the snapshots before the moves. Neither holding is copied.
    let src = snap!(input);
    let left: @(src.history === Box::value(old).history) =
        logical::congr(before, |t: Snap<Ticket<S, K, U, L, x, y>>| t.history);
    let output = restore_word(input) # (ok);
    let prior = snap!(output);
    let mid: @(prior.history === src.history) = _;
    let b = storage.fill(output);
    let same: @(Box::value(snap!(b)) === prior) = _;
    let right: @(Box::value(snap!(b)).history === prior.history) =
        logical::congr(same, |t: Snap<LiveWord<S, K, U, L, x, y>>| t.history);
    let first: @(prior.history === Box::value(old).history) = logical::trans(mid, left);
    let done: @(Box::value(snap!(b)).history === Box::value(old).history) = logical::trans(right, first);
    b
}

fn main() {}
"#,
    );
    proverb_testkit::checked::with_program(text, proverb_target::Target::host(), |_, _| ())
        .unwrap();
}

#[test]
fn a_wider_value_cannot_refill_a_smaller_box() {
    let text = r#"
use std::perm::{Heap, Abort};

fn main() -> u32 needs(Heap, Abort) {
    let b: Box<u32, Malloc> = Box::new(42u32).or_abort();
    let (old, storage) = b.into_parts();
    let wider = storage.fill(42u64);
    let _new = wider.into_inner();
    old
}
"#;
    let error =
        proverb_testkit::checked::with_program(text, proverb_target::Target::host(), |_, _| ())
            .unwrap_err();
    assert!(error.contains("elab.hole"), "{error}");
}

#[test]
fn a_generic_member_calls_what_its_bounds_supertrait_gives() {
    assert_source_returns_42(include_str!(
        "source-runs/generic-member-of-bounded-trait.prvb"
    ));
}

#[test]
fn a_member_of_a_generic_implementation_gives_a_result_with_its_proof() {
    assert_source_returns_42(include_str!(
        "source-runs/dependent-result-of-generic-impl.prvb"
    ));
}

#[test]
fn a_logical_argument_keeps_the_value_its_local_had_at_the_call() {
    assert_source_returns_42(include_str!("source-runs/index-argument-of-a-local.prvb"));
}

#[test]
fn a_field_names_what_meets_a_bound_at_the_arguments_own_arguments() {
    assert_source_returns_42(include_str!("source-runs/bounded-argument-in-field.prvb"));
}

#[test]
fn a_list_keeps_the_facts_of_values_that_hold_one_with_its_own_model() {
    assert_source_returns_42(include_str!("source-runs/own-model-in-fields.prvb"));
}

#[test]
fn moving_nested_boxes_through_vec_growth_preserves_the_first_value() {
    assert_source_returns_42(include_str!("source-runs/nested-vec-growth.prvb"));
}

#[test]
fn moving_a_logical_predicate_and_restoring_a_proof_keeps_the_word() {
    assert_source_returns_42(include_str!("../../elab/tests/restore-ghost-field.prvb"));
}

#[test]
fn float_bits_carry_ghost_predicates_and_preserve_nan_payloads() {
    assert_source_returns_42(include_str!("source-runs/float-ghost-cast.prvb"));
}

#[test]
fn explicit_models_execute_in_both_profiles_and_all_backends() {
    assert_source_returns_42(include_str!("../../elab/tests/generic-explicit-model.prvb"));
}

#[test]
fn several_places_are_passed_as_one_argument() {
    assert_source_returns_42(include_str!("source-runs/places-as-one-argument.prvb"));
}

#[test]
fn places_are_passed_in_nested_tuples() {
    assert_source_returns_42(include_str!("source-runs/places-in-nested-tuples.prvb"));
}

/// What a fact fixes a run-time number to is read into products and
/// predicates, as it is for a logical variable.
#[test]
fn a_known_run_time_number_is_read_into_the_facts() {
    assert_source_returns_42(include_str!("source-runs/known-run-time-numbers.prvb"));
}

#[test]
fn a_matches_fact_is_read_at_a_value_that_is_known() {
    assert_source_returns_42(include_str!(
        "source-runs/opened-facts-at-known-values.prvb"
    ));
}

#[test]
fn a_match_fact_is_read_at_a_variant_that_holds_a_tuple() {
    assert_source_returns_42(include_str!("source-runs/match-facts-over-tuples.prvb"));
}

#[test]
fn an_inherent_implementation_can_ask_more_than_its_type() {
    assert_source_returns_42(include_str!("source-runs/inherent-impl-bounds.prvb"));
}

#[test]
fn a_loop_indexes_beside_its_counter() {
    assert_source_returns_42(include_str!("source-runs/split-keeps-definitions.prvb"));
}

#[test]
fn a_shared_accessor_yields_the_chosen_move_only_field() {
    assert_source_returns_42(include_str!("../../elab/tests/shared-accessor-field.prvb"));
}

#[test]
fn a_copied_argument_is_read_before_the_call_takes_its_place() {
    assert_source_returns_42(include_str!("source-runs/argument-read-first.prvb"));
    // An element that is only borrowed is not copied: `i !== j` needs a proof.
    let borrowed = |needs: &str| {
        let source = format!(
            "fn copy(to: &mut u32, from: &u32) {{ to = from; }}
fn element(v: &mut [u32], i: usize, j: usize)
    needs(@(i < v.len()), @(j < v.len()), @({needs}))
{{
    copy(&mut v[i], &v[j]);
}}
fn main() -> u32 {{ 42 }}"
        );
        proverb_testkit::checked::with_program(&source, proverb_target::Target::host(), |_, _| ())
    };
    borrowed("i !== j").unwrap();
    assert!(borrowed("i <= j").is_err());
}

/// A fact on the elements of an array that was written to leaves the proofs
/// after it alone: its condition stays the bounds proof of the elements.
#[test]
fn a_fact_on_all_elements_keeps_the_condition_they_rely_on() {
    assert_source_returns_42(include_str!("source-runs/lengths-in-conditions.prvb"));
}

/// A condition that reads elements tells each branch what it found, by name
/// too, and is refused where an index may be out of bounds.
#[test]
fn conditions_state_what_they_read_of_elements() {
    let source = include_str!("source-runs/conditions-on-elements.prvb");
    assert_source_returns_42(source);
    // what the branch doesn't know is still refused
    let wrong = source.replace(
        "prove!(v[i] <= 5);\n        v[i]",
        "prove!(v[i] < 5);\n        v[i]",
    );
    assert_ne!(wrong, source);
    let check = |text: &str| {
        proverb_testkit::checked::with_program(text, proverb_target::Target::host(), |_, _| ())
    };
    let error = check(&wrong).unwrap_err();
    assert!(error.contains("example::both"), "{error}");
    let open = "fn main() -> u32 { 42 }
        fn f(v: &[u32], i: usize, x: u32) -> u32 {
            if x < 3 && v[i] < 5 { 1 } else { 2 }
        }";
    let error = check(open).unwrap_err();
    assert!(error.contains("no fact in scope proves"), "{error}");
}

/// Proofs read `v[i][j]` as the code does, and need `j` in bounds.
#[test]
fn proofs_read_elements_of_elements() {
    assert_source_returns_42(include_str!("source-runs/elements-of-elements.prvb"));
    let f = |j: u32| {
        format!(
            "fn f(v: &[[u32; 3]], i: usize) needs(@(i < v.len()), @(v[i][{j}] < 5)) {{ }}
            fn main() -> u32 {{ 42 }}"
        )
    };
    let check = |text: &str| {
        proverb_testkit::checked::with_program(text, proverb_target::Target::host(), |_, _| ())
    };
    check(&f(2)).unwrap();
    assert!(check(&f(3)).is_err());
}

/// A contract that fixes a slice's length to a number leaves the bounds of
/// `s[k..]` provable, and still refuses one past the end.
#[test]
fn a_slice_of_a_length_that_a_contract_fixes_can_be_cut() {
    assert_source_returns_42(include_str!("source-runs/slice-of-known-length.prvb"));
    assert_eq!(
        first_code(
            "fn f(s: &[u32]) needs(@(s.len() === 3)) { let _t = &s[4..]; } fn main() -> u32 { 42 }"
        ),
        "P0312"
    );
}

/// The length of an array of copies is its type's: nothing counts them.
#[test]
fn a_slice_of_a_large_array_has_a_known_length() {
    assert_source_returns_42(include_str!("source-runs/large-array-slices.prvb"));
    assert_eq!(
        first_code("fn main() -> u32 { let a = [42u32; 100000]; let s = &a[..]; s[100000] }"),
        "P0312"
    );
}

#[test]
fn small_values_arrive_whole_in_calls_and_results() {
    assert_source_returns_42(include_str!("source-runs/small-values.prvb"));
}

#[test]
fn an_if_with_a_large_condition_is_read_by_its_condition() {
    assert_source_returns_42(include_str!("source-runs/large-conditions.prvb"));
}

#[test]
fn biconditional_contracts_execute_in_both_profiles() {
    assert_source_returns_42(include_str!("../../elab/tests/biconditional-contract.prvb"));
}

#[test]
fn nested_field_reborrows_update_the_original_storage_across_a_call() {
    assert_source_returns_42(include_str!("../../elab/tests/projected-storage.prvb"));
}

#[test]
fn kept_generic_proofs_execute_with_dictionary_and_specialized_calls() {
    assert_source_returns_42(include_str!("../../elab/tests/generic-kept-proofs.prvb"));
}

#[test]
fn generic_kept_loops_execute_with_dictionary_and_specialized_calls() {
    assert_source_returns_42(include_str!("../../elab/tests/generic-kept-loops.prvb"));
}

#[test]
fn generic_field_write_preserves_a_linear_sibling_in_both_profiles() {
    assert_source_returns_42(include_str!("../../elab/tests/generic-record-edit.prvb"));
}

#[test]
fn using_blocks_keep_their_effects_and_return_values() {
    assert_source_returns_42(include_str!("../../elab/tests/using-block-results.prvb"));
}

#[test]
fn block_conditions_are_distinct_from_their_branches() {
    assert_source_returns_42(include_str!("../../elab/tests/block-conditions.prvb"));
}

#[test]
fn consuming_a_generic_record_proves_the_extracted_field() {
    assert_source_returns_42(include_str!("../../elab/tests/typed-linear-destruct.prvb"));
}

#[test]
fn sibling_tag_matches_keep_guard_order_across_payloads() {
    assert_source_returns_42(include_str!("../../elab/tests/sibling-tag-match.prvb"));
}

#[test]
fn a_matches_anywhere_in_a_condition_tells_both_sides_what_it_came_to() {
    assert_source_returns_42(include_str!("source-runs/matches-conditions.prvb"));
}

#[test]
fn a_matches_in_a_condition_states_no_more_than_it_came_to() {
    for (body, code) in [
        (
            "if matches!(o, Option::Some(k) if k < 5) { prove!(matches!(o, Option::Some(k) if k < 4)); }",
            "P0312",
        ),
        (
            "if !matches!(o, Option::Some(k) if k < 5) { prove!(!matches!(o, Option::Some(_))); }",
            "P0312",
        ),
        (
            "if n > 1 && matches!(o, Option::Some(_)) { } else { prove!(!matches!(o, Option::Some(_))); }",
            "P0312",
        ),
        (
            "if n > 1 || matches!(o, Option::Some(_)) { prove!(matches!(o, Option::Some(_))); }",
            "P0312",
        ),
        (
            "if matches!(o, Option::Some(_)) { o = Option::None; prove!(matches!(o, Option::Some(_))); }",
            "P0312",
        ),
        (
            "while matches!(o, Option::Some(_)) { break; } prove!(!matches!(o, Option::Some(_)));",
            "P0312",
        ),
        // a binding by reference holds the value while the guard runs
        (
            "if n > 1 && matches!(o, Option::Some(k) if { o = Option::None; k < 5 }) { }",
            "P0307",
        ),
    ] {
        let source =
            format!("use std::option::Option;\nfn f(mut o: Option<u32>, n: u32) {{ {body} }}");
        assert_eq!(first_code(&source), code, "{source}");
    }
}

#[test]
fn boolean_payload_patterns_capture_both_fields_before_a_guard_changes_the_parent() {
    assert_source_returns_42(include_str!("../../elab/tests/sibling-bool-match.prvb"));
}

#[test]
fn guarded_ticket_moves_only_on_success() {
    assert_source_returns_42(include_str!("../../elab/tests/guarded-place-transfer.prvb"));
}
#[test]
fn joined_generic_proofs_execute_with_dictionary_and_specialized_calls() {
    assert_source_returns_42(include_str!("../../elab/tests/generic-proof-join.prvb"));
}

#[test]
fn nested_generic_proofs_execute_with_dictionary_and_specialized_calls() {
    assert_source_returns_42(include_str!("../../elab/tests/generic-proof-forks.prvb"));
}

#[test]
fn generic_proof_exports_execute_with_dictionary_and_specialized_calls() {
    assert_source_returns_42(include_str!("../../elab/tests/generic-proof-exports.prvb"));
}

#[test]
fn character_models_and_arm_proofs_erase_in_both_profiles() {
    assert_source_returns_42(include_str!("../../elab/tests/character-match-proofs.prvb"));
}
#[test]
fn kept_generic_join_proofs_execute_with_dictionary_and_specialized_calls() {
    assert_source_returns_42(include_str!("../../elab/tests/generic-kept-joins.prvb"));
}

#[test]
fn conditional_generic_proofs_execute_with_dictionary_and_specialized_calls() {
    assert_source_returns_42(include_str!(
        "../../elab/tests/generic-conditional-proofs.prvb"
    ));
}
#[test]
fn historical_generic_proofs_execute_with_dictionary_and_specialized_calls() {
    assert_source_returns_42(include_str!(
        "../../elab/tests/generic-historical-proofs.prvb"
    ));
}

#[test]
fn earlier_values_are_read_before_a_later_operand_mutates_the_place() {
    assert_source_returns_42(
        r#"
struct Pair { second: u32, first: u32 }
fn reset(x: &mut u32) -> u32 { x = 100; 2 }
fn consume(x: u32, y: u32) -> bool { x == 40 && y == 2 }
fn main() -> u32 needs(Abort) {
    let mut x = 40u32;
    assert(consume(x, reset(&mut x)));
    x = 40;
    let p = Pair { first: x, second: reset(&mut x) };
    assert(p.first == 40 && p.second == 2);
    x = 40;
    let a = [x, reset(&mut x)];
    assert(a[0] == 40 && a[1] == 2);
    x = 40;
    let (before, after) = (x, reset(&mut x));
    assert(before == 40 && after == 2 && x == 100);
    42
}
"#,
    );
}

#[test]
fn a_shared_accessor_uses_its_slice_offset_and_extent() {
    assert_source_returns_42(include_str!(
        "../../elab/tests/shared-accessor-slice-element.prvb"
    ));
}

#[test]
fn inherited_static_and_receiver_calls_execute_in_both_profiles() {
    assert_source_returns_42(include_str!(
        "../../types/tests/ui/inherited-qualifier/app/main.prvb"
    ));
}

#[test]
fn standard_aggregates_keep_generic_field_types_across_both_profiles() {
    assert_source_returns_42(include_str!(
        "../../elab/tests/standard-aggregate-fields.prvb"
    ));
}

#[test]
fn capture_scalars_and_field_models_before_matching() {
    for text in [
        include_str!("../../elab/tests/scalar-arm-bindings.prvb"),
        include_str!("../../elab/tests/shared-match-field.prvb"),
        include_str!("../../elab/tests/generic-field-holds.prvb"),
        include_str!("../../elab/tests/indexed-match-holds.prvb"),
        include_str!("../../elab/tests/common-match-return.prvb"),
        include_str!("../../elab/tests/exclusive-field-model.prvb"),
        // `mach.assign` through a split tuple and a unit place
        include_str!("../../elab/tests/replace-split-tuple.prvb"),
    ] {
        assert_source_returns_42(text);
    }
}

#[test]
fn pass_runtime_proof_inputs_and_transitive_requirements() {
    for text in [
        include_str!("../../elab/tests/runtime-proof-input.prvb"),
        include_str!("../../elab/tests/transitive-proof-requirement.prvb"),
    ] {
        assert_source_returns_42(text);
    }
}

#[test]
fn erase_concrete_and_recursive_trait_evidence() {
    for text in [
        include_str!("../../elab/tests/generic-concrete-certificates.prvb"),
        include_str!("../../elab/tests/generic-member-certificates.prvb"),
        include_str!("../../elab/tests/generic-own-operation-contracts.prvb"),
        include_str!("../../elab/tests/generic-implementation-laws.prvb"),
        include_str!("../../elab/tests/generic-implementation-defaults.prvb"),
        include_str!("../../elab/tests/generic-implementation-contracts.prvb"),
        include_str!("../../elab/tests/generic-recursive-contracts.prvb"),
        include_str!("../../elab/tests/generic-recursive-member.prvb"),
        include_str!("../../elab/tests/generic-mutual-contracts.prvb"),
        include_str!("../../elab/tests/generic-unfold-equations.prvb"),
        include_str!("../../elab/tests/generic-proof-sequence.prvb"),
    ] {
        proverb_testkit::checked::with_program(
            text,
            proverb_target::Target::host(),
            |checked, _| {
                assert!(
                    checked
                        .program()
                        .definitions
                        .iter()
                        .any(|def| def.name.contains("example::")),
                    "{text}"
                );
            },
        )
        .unwrap();
        assert_source_returns_42(text);
    }
}

/// A logic fn with a measure opens at a value read from a run-time place,
/// also one that a loop has written.
#[test]
fn a_measured_logic_fn_opens_at_run_time_values() {
    assert_source_returns_42(include_str!("source-runs/unfold-measured-at-places.prvb"));
}

/// A type that holds itself through `Box` or `Vec` has facts about its
/// values (`types.snapshot.recursive`).
#[test]
fn lists_and_trees_have_facts() {
    assert_source_returns_42(include_str!("source-runs/facts-about-lists-and-trees.prvb"));
}

/// Runtime types that contain each other have facts, and logic fns that call
/// each other describe them (`types.group`, `logic.fn.total.group`).
#[test]
fn types_that_contain_each_other_have_facts() {
    assert_source_returns_42(include_str!(
        "source-runs/types-that-contain-each-other.prvb"
    ));
}

/// A struct or enum that holds one with a record of typed memory is on the
/// record's universe level itself (RFC 0159).
#[test]
fn records_inside_other_types_have_facts() {
    assert_source_returns_42(include_str!("source-runs/records-inside-other-types.prvb"));
}

/// A `match` in logic gives each arm an equation at the type matched on,
/// whose universe is not always that of ordinary types (RFC 0159).
#[test]
fn a_logic_match_reads_an_enum_that_holds_a_record() {
    assert_source_returns_42(include_str!("source-runs/match-on-records-in-enums.prvb"));
}

/// The drop of a whole value takes a type of any level (`core.ctx.drop`).
#[test]
fn a_generic_value_that_holds_a_record_is_dropped() {
    assert_source_returns_42(include_str!("source-runs/drop-values-with-records.prvb"));
}

/// Facts about a value of an enum are at the universe of its snapshot type,
/// and those about its model at that of its model type.
#[test]
fn facts_about_an_enum_that_holds_a_record_are_proved() {
    assert_source_returns_42(include_str!(
        "source-runs/facts-about-enums-with-records.prvb"
    ));
}

#[test]
fn facts_about_tuples_and_arrays_of_records_are_proved() {
    assert_source_returns_42(include_str!(
        "source-runs/tuples-and-arrays-of-records.prvb"
    ));
}

#[test]
fn logic_fns_in_a_cycle_end_by_their_measures() {
    assert_source_returns_42(include_str!("source-runs/logic-fns-in-a-cycle.prvb"));
}

/// The places an accessor yields together are one place, a tuple, wherever
/// a place may stand (`values.place`, `fn.accessor.one`).
#[test]
fn places_yielded_together_are_lent_named_and_assigned_as_one() {
    assert_source_returns_42(include_str!("source-runs/yielded-places-lent.prvb"));
}

/// Lending them together holds each as lending it by itself does.
#[test]
fn places_yielded_together_are_held_while_they_are_lent() {
    const PAIR: &str = "struct Pair { a: u32, b: u32 }
impl Pair {
    fn both(&self) -> (&u32, &u32) { (self.a, self.b) }
    fn both_mut(&mut self) -> (&mut u32, &mut u32) { (self.a, self.b) }
}
fn set(t: &mut (u32, u32)) { t.0 = 9; }
fn copy(to: &mut (u32, u32), from: &(u32, u32)) { to.0 = from.0; }";
    for (body, code) in [
        ("let t = &p.both(); p.a = 1; t.0", "P0307"),
        ("let t = &mut p.both_mut(); p.a = 1; t.0", "P0307"),
        ("let t = &mut p.both_mut(); copy(&mut t, &t); t.0", "P0307"),
        ("let t = &p.both(); set(&mut t); t.0", "P0210"),
        ("let t = &p.both_mut(); t.0 = 1; t.0", "P0210"),
        // right, but not supported (issues/second-name-for-yielded-places.md)
        ("let t = &mut p.both_mut(); let u = &mut t; u.0", "P0300"),
        (
            "let t = &mut p.both_mut(); if t.1 == 2 { t.0 = 5; } t.0",
            "P0300",
        ),
        (
            "let t = &mut p.both_mut(); while t.1 == 2 { set(&mut t); } t.0",
            "P0300",
        ),
        (
            "match &mut p.both_mut() { (x, y) => { x = 5; } } p.a",
            "P0300",
        ),
    ] {
        let source =
            format!("{PAIR} fn f() -> u32 {{ let mut p = Pair {{ a: 1, b: 2 }}; {body} }}");
        assert_eq!(first_code(&source), code, "{body}");
    }
    // nor is such a pair moved out through its name
    let moved = "struct N { n: u32 }
struct Pair { a: N, b: N }
impl Pair { fn both(&self) -> (&N, &N) { (self.a, self.b) } }
fn f(p: Pair) -> u32 { let t = &p.both(); let v = t; v.0.n }";
    assert_eq!(first_code(moved), "P0308");
}

#[test]
fn proof_fields_quantify() {
    assert_source_returns_42(include_str!("source-runs/quantified-proof-fields.prvb"));
}

#[test]
fn an_owner_moves_out_of_a_wrapper_by_coerce() {
    assert_source_returns_42(include_str!("source-runs/coerce-out-of-a-wrapper.prvb"));
}

#[test]
fn recursion_on_run_time_values_ends_by_their_measure() {
    assert_source_returns_42(include_str!("source-runs/measure-of-lists-and-trees.prvb"));
}

#[test]
fn a_measure_works_at_the_upper_type_level() {
    assert_source_returns_42(include_str!("source-runs/measure-at-the-upper-level.prvb"));
}

/// The model of a type depends on its arguments' models alone where its
/// fields do, so a fact about an `Option<Nat>` is one about an
/// `Option<usize>` (`types.logical.model.structural`).
#[test]
fn contracts_speak_of_options_of_numbers() {
    assert_source_returns_42(include_str!(
        "source-runs/contracts-on-options-of-numbers.prvb"
    ));
}

/// A type with a `Snap<T>` field, or that holds such a type, has a model
/// that takes its argument's snapshot type too.
#[test]
fn models_that_keep_snapshots() {
    assert_source_returns_42(include_str!("source-runs/models-that-keep-snapshots.prvb"));
}

/// A logic fn with a measure may match on the value it measures, and its
/// equation is proved through the `match` (`logic.fn.total`).
#[test]
fn a_measured_logic_fn_matches_on_its_measured_value() {
    assert_source_returns_42(include_str!("source-runs/match-on-measured-value.prvb"));
}

/// The core has case analysis of every type into every level, not only into
/// the levels of propositions and ordinary types.
#[test]
fn a_logic_match_gives_a_type_of_any_level() {
    assert_source_returns_42(include_str!("source-runs/match-into-any-level.prvb"));
}

#[test]
fn select_the_first_matching_borrowed_payload() {
    for text in [
        include_str!("../../elab/tests/borrowed-enum-match.prvb"),
        include_str!("../../elab/tests/shared-accessor-payload.prvb"),
        include_str!("../../elab/tests/generic-shared-accessor-payload.prvb"),
        include_str!("../../elab/tests/ordered-enum-wildcard.prvb"),
    ] {
        assert_source_returns_42(text);
    }
}

#[test]
fn owned_abort_crosses_joins_and_loop_edges() {
    assert_source_returns_42(
        r#"
fn main() -> u32 needs(Abort) {
    let mut again = true;
    loop {
        if again {
            again = false;
            let before_continue = false || again;
            continue;
        }
        assert(!again && true);
        break;
    }
    assert(true && true);
    42
}
"#,
    );
}

#[test]
fn logical_associated_types_erase_after_source_witnesses_are_checked() {
    assert_source_returns_42(include_str!(
        "../../elab/tests/logical-associated-witness.prvb"
    ));
}

#[test]
fn scalar_receiver_snapshots_survive_source_checking_and_erase() {
    assert_source_returns_42(include_str!("../../elab/tests/snapshot-self-witness.prvb"));
}

#[test]
fn record_snapshots_and_enum_snapshot_signatures_erase() {
    assert_source_returns_42(include_str!(
        "../../elab/tests/aggregate-snapshot-witness.prvb"
    ));
}

#[test]
fn concrete_entry_snapshots_erase_in_each_compile_profile() {
    assert_source_returns_42(include_str!("../../elab/tests/scalar-entry-snapshot.prvb"));
}

#[test]
fn aggregate_generic_models_execute_in_both_profiles() {
    assert_source_returns_42(include_str!("../../elab/tests/generic-struct-models.prvb"));
}

#[test]
fn enum_generic_models_execute_in_both_profiles() {
    assert_source_returns_42(include_str!("../../elab/tests/generic-enum-models.prvb"));
}

#[test]
fn signed_generic_models_execute_in_both_profiles_and_all_backends() {
    source::compare(
        include_str!("../../elab/tests/generic-signed-models.prvb"),
        "returns -42",
        false,
    );
}

#[test]
fn checked_snapshot_signatures_erase_in_both_profiles() {
    assert_source_returns_42(include_str!("../../elab/tests/snapshot-signatures.prvb"));
}

#[test]
fn checked_scalar_snapshot_reads_erase_in_both_profiles() {
    assert_source_returns_42(include_str!("../../elab/tests/snapshot-reads.prvb"));
}

#[test]
fn facts_that_a_proof_does_not_need_do_not_slow_it() {
    assert_source_returns_42(include_str!("source-runs/many-conditional-facts.prvb"));
}

#[test]
fn a_match_on_two_enums_proves_each_answer() {
    assert_source_returns_42(include_str!("source-runs/match-on-two-enums.prvb"));
}

#[test]
fn a_derived_eq_on_an_enum_tells_its_variants_apart() {
    assert_source_returns_42(include_str!("source-runs/derived-enum-equality.prvb"));
}

#[test]
fn a_derived_relation_compares_variants_before_fields() {
    assert_source_returns_42(include_str!("source-runs/derived-relations-by-number.prvb"));
}

#[test]
fn a_derived_relation_proves_nothing_false() {
    use proverb_testkit::litmus;

    for (claim, holds) in [
        ("K::A(x) == K::A(y) <==> x === y", true),
        ("K::A(x) == K::A(y)", false),
        ("K::A(x) == K::B(x)", false),
        ("K::C == K::D", false),
        ("K::C == K::A(x)", false),
        ("!(K::A(x) == K::A(y))", false),
    ] {
        let text = format!(
            "use std::logical::PartialEquiv;
#[derive(Copy, Model(derive(PartialEquiv)))]
enum K {{ A(u8), B(u8), C, D }}
fn claim(x: u8, y: u8) gives(@({claim})) {{}}"
        );
        let report = litmus::report(&text);
        let errors: Vec<_> = report.all().map(|e| e.code.as_str()).collect();
        if holds {
            assert!(errors.is_empty(), "{claim}: {errors:?}");
        } else {
            assert_eq!(errors, ["P0312"], "{claim}");
        }
    }
}

/// An arm for each pair of variants would be 40,000 of them in each of the
/// relation, its laws and `eq`.
#[test]
fn a_derived_eq_takes_an_enum_of_200_variants() {
    let variants: Vec<String> = (0..200).map(|i| format!("V{i}")).collect();
    assert_source_returns_42(&format!(
        "use std::cmp::{{Eq, PartialEq}};
use std::logical::{{Equiv, PartialEquiv}};
#[derive(Copy, Model(derive(PartialEquiv, Equiv)), PartialEq, Eq)]
enum Kind {{ {} }}
fn main() -> u32 {{
    let (a, b, c) = (Kind::V7, Kind::V199, Kind::V199);
    if b == c && a != b {{ 42 }} else {{ 1 }}
}}",
        variants.join(", ")
    ));
}

#[test]
fn a_loop_to_a_computed_end_indexes_a_slice() {
    assert_source_returns_42(include_str!("source-runs/range-loop-bound.prvb"));
}

#[test]
fn a_flag_known_by_another_name_decides_what_it_means() {
    assert_source_returns_42(include_str!("source-runs/flag-through-a-result.prvb"));
}

/// The flag's other value says nothing, and neither does another flag.
#[test]
fn a_flag_known_by_another_name_decides_nothing_else() {
    const FNS: &str = "fn dec(x: u32) -> (r: u32, q: bool) needs(@(0 < x)) \
        gives(@(r + 1 === x), @(!q ==> r !== 0)) { (x - 1, x == 1) }\n\
        fn same(b: bool) -> (r: bool) gives(@(r === b)) { b }\n";
    for body in [
        "let (r, q) = dec(n); if same(q) { prove!(0 < r); }",
        "let (r, q) = dec(n); if same(q) { return; } prove!(q === true);",
        "let (r, q) = dec(n); if same(c) { return; } prove!(0 < r);",
    ] {
        let source = format!("{FNS}fn f(n: u32, c: bool) needs(@(0 < n)) {{ {body} }}");
        let report = proverb_testkit::litmus::report(&source);
        let error = report.all().next().expect(&source);
        assert_eq!(error.code, "P0312", "{body}: {}", error.rendered);
    }
}

#[test]
fn a_tuple_type_names_a_local() {
    assert_source_returns_42(include_str!("source-runs/tuple-type-names-local.prvb"));
}

#[test]
fn generic_while_conditions_execute_in_both_profiles() {
    assert_source_returns_42(include_str!("source-runs/explicit-while-conditions.prvb"));
}

#[test]
fn a_supertrait_at_two_arguments_reaches_each_implementation() {
    assert_source_returns_42(include_str!("source-runs/supertrait-at-two-arguments.prvb"));
}

#[test]
fn erased_member_calls_select_the_override_or_default() {
    let laws = include_str!("../../elab/tests/charter-laws.prvb");
    let member = include_str!("../../elab/tests/deed-charter-member.prvb");
    let source = laws.replace("fn main() -> u32 { 42 }", member);
    let (head, implementation) = source.split_once("impl CertifyDeed for bool {").unwrap();
    let (body, main) = implementation.split_once("\n}\n").unwrap();
    let (_, proof) = body.split_once("-> @(R::valid(stake))").unwrap();
    let default = head.replace(
        "-> @(R::valid(stake));",
        &format!("-> @(R::valid(stake)){proof}"),
    ) + "impl CertifyDeed for bool {}\n"
        + main;
    assert!(default.contains("impl CertifyDeed for bool {}"));
    for program in [&source, &default] {
        let generic = program
            .replace(
                "fn main() -> u32 {",
                "fn certify<S: CertifyDeed>() -> u32 {",
            )
            .replace("<bool as CertifyDeed>", "<S as CertifyDeed>")
            + "\nfn main() -> u32 { certify<bool>() }";
        // Method parameters have ordinary level. Exercise both bodies at
        // Piece, and test the level-polymorphic relay separately below.
        for call in [program, &generic] {
            source::compare_with(call, "returns 42", false, |ir| {
                assert!(ir.functions.iter().all(|f| !f.name.contains("observe")));
            });
        }
    }
}

#[test]
fn erased_member_calls_relay_a_generic_charter() {
    let laws = include_str!("../../elab/tests/charter-laws.prvb");
    let member = include_str!("../../elab/tests/deed-charter-trait.prvb");
    let source = laws.replace("fn main() -> u32 { 42 }", member);
    let relay = source.replace(
        "<By<Piece> as CertifyDeed<Piece>>::observe<key, e>(&share)",
        "certify<Piece, By<Piece>, key, e>(&share)",
    ) + include_str!("../../elab/tests/deed-charter-relay.prvb");
    assert!(relay.contains("certify<Piece, By<Piece>, key, e>(&share)"));
    for call in [&source, &relay] {
        source::compare_with(call, "returns 42", false, |ir| {
            assert!(ir.functions.iter().all(|f| !f.name.contains("observe")));
        });
    }
}

/// A projection declared `Copy` is copied, not moved, when a generic body
/// uses it twice, and a tuple of it ends with no drop (`gen.assoc.copy`).
#[test]
fn a_copy_projection_used_twice_in_a_generic_body_runs() {
    assert_source_returns_42(
        "trait Mint { type Out: Copy; fn make(&self) -> Out; } \
         struct Booth { next: u32 } \
         impl Mint for Booth { type Out = u32; fn make(&self) -> u32 { self.next } } \
         fn twice<M: Mint>(m: &M) -> (M::Out, M::Out) { let o = m.make(); (o, o) } \
         fn main() -> u32 { let b = Booth { next: 42 }; let (x, _) = twice(&b); x }",
    );
}

/// The size and alignment a proof computes for a type are the ones every
/// backend gives it (`mach.value.size`).
#[test]
fn proofs_know_the_sizes_the_backends_use() {
    assert_source_returns_42(include_str!("source-runs/layout-sizes.prvb"));
}

#[test]
fn a_quotient_of_a_difference_has_the_facts_of_one() {
    assert_source_returns_42(include_str!("source-runs/int-quotients.prvb"));
}

/// `/` on `Int` rounds toward zero, so a remainder can be negative. Nothing
/// is known of one by a divisor that is no positive numeral.
#[test]
fn a_quotient_of_an_int_has_no_other_facts() {
    for source in [
        "logic fn f(z: Int) -> @(0 <= z % 8) { _ }",
        "logic fn f(z: Int) -> @(z / 8 * 8 <= z) { _ }",
        "logic fn f(z: Int, h: @(-7 === z)) -> @(z / 2 === -4) { _ }",
        "logic fn f(z: Int, m: Int) -> @(z % m < m) { _ }",
        "logic fn f(z: Int) -> @(z % 0 < 1) { _ }",
        "logic fn f(z: Int) -> @(z % -8 < 8) { _ }",
        "fn f(n: u64) needs(@(0 < n)) { prove!((n - 1) % 8 < 7); }",
        "fn f(a: u64, b: u64) needs(@(b <= a), @((a - b) % 8 === 0)) { prove!(a % 8 === 0); }",
    ] {
        let report = proverb_testkit::litmus::report(source);
        let error = report.all().next().expect(source);
        assert_eq!(error.code, "P0312", "{source}: {}", error.rendered);
    }
}

/// `rem_once` agrees with `%` below twice the divisor, on every unsigned
/// type. Its contract says so, and is enough to index with the result.
#[test]
fn a_remainder_by_one_subtraction_is_the_remainder() {
    assert_source_returns_42(include_str!("source-runs/rem-once.prvb"));
}

/// The natural of an `Int` is what its own proof says it is, whatever bound
/// the scope has.
#[test]
fn an_integer_passed_as_a_natural_is_that_number() {
    assert_source_returns_42(include_str!("source-runs/naturals-of-integers.prvb"));
}

/// It is that number and no other: each bound is exact.
#[test]
fn an_integer_passed_as_a_natural_is_no_other_number() {
    let callee = "logic fn f(x: Nat, y: Nat, h: @(x === y)) -> Nat { x }\n";
    for source in [
        "logic fn g(a: Nat, b: Nat, h: @(b <= a)) -> Nat { f(a - b, a - b + 1, _) }",
        "logic fn g(z: Int, h: @(0 <= z)) -> Nat { f(z, 0, _) }",
        "logic fn g(z: Int) -> Nat { f(z, z, _) }",
        "logic fn g(a: Nat) -> Nat { f(a - 1, a - 1, _) }",
    ] {
        let report = proverb_testkit::litmus::report(&format!("{callee}{source}"));
        let error = report.all().next().expect(source);
        assert_eq!(error.code, "P0312", "{source}: {}", error.rendered);
    }
}

#[test]
fn logical_integer_order_proofs_erase_from_generic_comparisons() {
    assert_source_returns_42(concat!(
        include_str!("../../elab/tests/logical-order-client.prvb"),
        r#"
        fn main() -> u32 {
            let x = 0u8;
            let y = 255u8;
            if ordered_pair(&x, &y) && ordered_pair(&y, &y) && !ordered_pair(&y, &x) {
                42
            } else {
                0
            }
        }
        "#
    ));
}

#[test]
fn tuple_lexicographic_order_matches_rust() {
    let values = [(0u8, 255u8), (1, 0), (1, 1), (255, 0)];
    let mut program = String::from("use std::cmp::Ordering;\nfn main() -> u32 {\n");
    for (i, (a, b)) in values.iter().enumerate() {
        program.push_str(&format!("let v{i} = ({a}u8, {b}u8);\n"));
    }
    for (i, x) in values.iter().enumerate() {
        for (j, y) in values.iter().enumerate() {
            let expected = x.cmp(y);
            let le = expected.is_le();
            program.push_str(&format!(
                "if (v{i} <= v{j}) != {le} {{ return 0; }}\n\
                 if !matches!(<(u8, u8) as Ord>::cmp(&v{i}, &v{j}), Ordering::{expected:?}) {{ return 0; }}\n"
            ));
        }
    }
    program.push_str("42 }");
    assert_source_returns_42(&program);
}

#[test]
fn comparison_direction_matches_rust_through_twelve_fields() {
    let mut program = String::from(include_str!("../../elab/tests/comparison-direction.prvb"));
    program.push_str("\nfn main() -> u32 {\n");
    let examples = [
        [0_u8; 12],
        [1; 12],
        [2; 12],
        {
            let mut last = [1; 12];
            last[11] = 2;
            last
        },
        {
            let mut first = [0; 12];
            first[0] = 2;
            first
        },
    ];
    for (i, values) in examples.iter().enumerate() {
        let fields = values
            .iter()
            .map(|v| format!("{v}u8"))
            .collect::<Vec<_>>()
            .join(", ");
        program.push_str(&format!("let v{i} = ({fields});\n"));
    }
    let examples =
        examples.map(|[a, b, c, d, e, f, g, h, i, j, k, l]| (a, b, c, d, e, f, g, h, i, j, k, l));
    for (i, left) in examples.iter().enumerate() {
        for (j, right) in examples.iter().enumerate() {
            program.push_str(&format!(
                "if ordered(&v{i}, &v{j}) != {} {{ return 0; }}\n\
                 if strict(&v{i}, &v{j}) != {} {{ return 0; }}\n",
                left <= right,
                left < right,
            ));
        }
    }
    program.push_str("42\n}\n");
    assert_source_returns_42(&program);
}

#[test]
fn runtime_code_computes_the_numbers_of_the_logic_it_takes() {
    assert_source_returns_42(include_str!("source-runs/numbers-of-the-logic.prvb"));
}

#[test]
fn a_value_of_the_logic_is_assigned_as_a_proof_is() {
    assert_source_returns_42(include_str!(
        "source-runs/values-of-the-logic-assigned.prvb"
    ));
}

#[test]

fn a_write_through_a_borrow_shows_only_in_the_place_it_borrows() {
    assert_source_returns_42(include_str!("source-runs/borrow-exclusive.prvb"));
}

#[test]
fn a_fact_about_a_variable_tells_what_it_says_of_its_definition() {
    assert_source_returns_42(include_str!("source-runs/linear-definitions.prvb"));
}

#[test]
fn linear_solves_the_equations_of_many_steps() {
    assert_source_returns_42(include_str!("source-runs/linear-many-steps.prvb"));
}

/// Checking a body takes no stack for each of its statements. The call of
/// `least` needs a proof, and the body is copied to hold it.
#[test]
fn a_function_may_have_thousands_of_statements() {
    let steps: String = (0..3000)
        .map(|k| format!("let _a{k} = same({k}); "))
        .collect();
    assert_source_returns_42(&format!(
        "fn same(x: u32) -> (r: u32) gives(@(r === x)) {{ x }}
         fn least(x: u32, y: u32) -> u32 needs(@(x <= y)) {{ x }}
         fn long(x: u32) -> u32 {{ let y = same(x); {steps} least(x, y) }}
         fn main() -> u32 {{ long(42) }}"
    ));
}

#[test]
fn linear_counts_the_facts_that_can_help() {
    assert_source_returns_42(include_str!("source-runs/linear-many-masks.prvb"));
}

/// A loop unrolled by hand names every step, and each is one more unknown for
/// `linear`, up to its limit of 64.
#[test]
fn linear_follows_sixty_named_steps() {
    let steps: String = (0..60)
        .map(|k| format!("let i{} = i{k} + 1; ", k + 1))
        .collect();
    assert_source_returns_42(&format!(
        "fn walk(i0: u32, n: u32) -> (r: u32) needs(@(i0 + 60 < n)) gives(@(r < n)) {{ {steps} i60 }}
         fn main() -> u32 {{ walk(2, 100).wrapping_sub(20) }}"
    ));
}

/// A definition adds only what it says: the bound is exact, and a variable
/// says nothing of the value that another one with its name had.
#[test]
fn a_fact_about_a_variable_tells_no_more_than_its_definition() {
    for source in [
        "fn f(v: u32) needs(@(v < 100)) { let q = v + 1; if q < 7 { prove!(v < 5); } }",
        "fn f(v: u32) { let h = v / 2; if h >= 7 { prove!(v >= 15); } }",
        "fn f(v: i32) needs(@(-100 < v), @(v < 100)) { let q = v + 1; prove!(q < 100); }",
        "fn f(v: u32) needs(@(v < 100)) { let mut q = v + 1; q = 3; if q < 7 { prove!(v < 7); } }",
        "fn f(v: u32) needs(@(v < 100)) { let q = v + 1; let q = 3u32; if q < 7 { prove!(v < 7); } }",
    ] {
        let report = proverb_testkit::litmus::report(source);
        let error = report.all().next().expect(source);
        assert_eq!(error.code, "P0312", "{source}: {}", error.rendered);
    }
}

#[test]
fn a_disequality_no_proof_takes_uses_up_no_split() {
    assert_source_returns_42(include_str!("source-runs/linear-unequal.prvb"));
}

/// A `!=` fact excludes one value and no other, and at most three are used.
#[test]
fn a_disequality_excludes_only_its_value() {
    for source in [
        "fn f(i: u32, n: u32) needs(@(i <= n), @(i != 7), @(i != 14), @(i != 21), @(i != 28)) { prove!(i < n); }",
        "fn f(i: u32, n: u32) needs(@(i <= n), @(i != 7), @(i != n)) { prove!(i + 1 < n); }",
        "fn f(i: u32) needs(@(i != 0), @(i != 2)) { prove!(2 <= i); }",
        "fn f(i: u32) needs(@(i != 0), @(i != 1), @(i != 2), @(i != 3)) { prove!(4 <= i); }",
    ] {
        let report = proverb_testkit::litmus::report(source);
        let error = report.all().next().expect(source);
        assert_eq!(error.code, "P0312", "{source}: {}", error.rendered);
    }
}

/// The function that makes a descriptor returns it by value: its own slot
/// has ended when the caller reads the place.
#[test]
fn a_returned_slice_outlives_the_function_that_cut_it() {
    assert_source_returns_42(include_str!("source-runs/lent-slice.prvb"));
}

/// A copy of the descriptor would lose a write to the field beside it.
#[test]
fn a_returned_struct_holds_a_slice_and_nothing_else() {
    let source = "struct Tail { FIELD xs: [u32] }
        fn same(t: &Tail) -> (r: &Tail) { t }
        fn main() -> u32 { 42 }";
    let alone = proverb_testkit::litmus::erased(&source.replace("FIELD", ""));
    if let Some(error) = alone.all().next() {
        panic!("{}", error.rendered);
    }
    let beside = proverb_testkit::litmus::erased(&source.replace("FIELD", "n: u32,"));
    let error = beside.all().next().expect("a slice next to another field");
    assert_eq!(error.code, "P0300", "{}", error.rendered);
    assert!(error.message.contains("a slice next to other fields"));
}

#[test]
fn a_search_reads_no_more_than_the_slice_it_borrows() {
    assert_source_returns_42(include_str!("source-runs/slice-search.prvb"));
}

/// A use of a place that holds no value says so, whatever the use is
/// (`values.local`, `values.element.move`): the program is at fault, and not
/// the compiler.
#[test]
fn a_use_of_a_place_with_no_value_says_so() {
    const TYPES: &str = "enum E { A(u64), B }
        struct N { k: u64 }
        struct S { a: u64, b: [N; 2] }
        fn read(x: &u64) { }
        fn write(x: &mut u64) { }
        fn all(x: &[u64]) { }
        fn eat(x: [N; 2]) { }
        fn fold(x: E) { }";
    // of a type that is `Copy`, whose value is never moved out
    for (ty, uses) in [
        (
            "u64",
            &["read(&s);", "write(&mut s);", "let t = &s;"] as &[&str],
        ),
        (
            "[u64; 2]",
            &[
                "s[0] = 5;",
                "s[0] += 1;",
                "let y = s[0];",
                "read(&s[0]);",
                "let t = &mut s[0];",
                "all(&s[0..1]);",
                "let t = &s;",
                "let n = s.len();",
                "if n > 3 { s = [1, 2]; } let y = s[0];",
            ],
        ),
        (
            "[[u64; 2]; 2]",
            &["s[0][1] = 5;", "s[0] = [1, 2];", "let y = s[0][1];"],
        ),
        ("(u64, [u64; 2])", &["let y = s.0;", "s.1[0] = 5;"]),
    ] {
        for body in uses {
            let source = format!("{TYPES} fn f(n: u64) {{ let mut s: {ty}; {body} }}");
            assert_eq!(first_code(&source), "P0303", "{ty}: {body}");
        }
    }
    // of any other type: moved out, or never given
    for (ty, uses) in [
        (
            "[N; 2]",
            &[
                "s[0] = N { k: 1 };",
                "let n = s.len();",
                "s = v; eat(s); let y = s[0].k;",
                "s = v; eat(s); let t = &s;",
            ] as &[&str],
        ),
        (
            "S",
            &[
                "let y = s.a;",
                "s.b[0].k = 5;",
                "let t = &s;",
                "read(&s.a);",
            ],
        ),
        (
            "E",
            &[
                "match s { E::A(x) => { }, E::B => { } }",
                "if let E::A(x) = &s { }",
                "s = E::B; fold(s); if matches!(s, E::B) { }",
            ],
        ),
    ] {
        for body in uses {
            let source = format!("{TYPES} fn f(v: [N; 2]) {{ let mut s: {ty}; {body} }}");
            assert_eq!(first_code(&source), "P0310", "{ty}: {body}");
        }
    }
    let partly = format!("{TYPES} fn f(s: S) {{ eat(s.b); let t = &s; }}");
    assert_eq!(first_code(&partly), "P0304");
}

fn first_code(source: &str) -> String {
    let report = proverb_testkit::litmus::report(source);
    let error = report.all().next().expect(source);
    error.code.to_string()
}

#[test]
fn a_trait_s_logic_fn_takes_the_snapshot_of_a_struct_or_enum() {
    assert_source_returns_42(include_str!("source-runs/law-over-snapshot.prvb"));
}

#[test]
fn array_fills_store_the_value_in_every_element() {
    assert_source_returns_42(include_str!("source-runs/array-fills.prvb"));
}

#[test]
fn a_loop_keeps_the_fact_about_the_elements_it_has_written() {
    assert_source_returns_42(include_str!("source-runs/filled-prefix.prvb"));
}

#[test]
fn facts_of_earlier_element_writes_do_not_slow_the_next_bounds_proof() {
    assert_source_returns_42(include_str!("source-runs/many-element-writes.prvb"));
}

#[test]
fn elements_written_by_calls_are_known() {
    assert_source_returns_42(include_str!("source-runs/elements-written-by-calls.prvb"));
}

#[test]
fn a_function_works_at_the_ends_of_its_parameter_s_limits() {
    assert_source_returns_42(include_str!("source-runs/parameter-limits.prvb"));
}

#[test]
fn a_proof_reads_a_difference_that_a_proof_in_the_goal_names() {
    assert_source_returns_42(include_str!("source-runs/subtraction-in-a-proof.prvb"));
}

#[test]
fn a_law_denies_a_member_or_goes_on_from_it() {
    assert_source_returns_42(include_str!("source-runs/laws-over-members.prvb"));
}

/// A Corp that is not the Heap keeps a value that may not be lost, because it
/// says which claim owns it (`corp.owns`). If it says that no claim does, its
/// law `owns_stored` has no proof.
#[test]
fn a_programs_own_corp_keeps_a_value_that_may_not_be_lost() {
    let text = include_str!("source-runs/own-corp.prvb");
    assert_source_returns_42(text);
    let owns = "claimed((x.at)(l.addr().blk)) === true";
    assert_eq!(text.matches(owns).count(), 1);
    let error = proverb_testkit::checked::with_program(
        &text.replace(owns, "true === false"),
        proverb_target::Target::host(),
        |_, _| (),
    )
    .unwrap_err();
    assert!(error.contains("the strategy found no proof"), "{error}");
}

#[test]
fn a_named_matches_states_its_guard_of_the_pattern_s_bindings() {
    assert_source_returns_42(include_str!("source-runs/named-matches.prvb"));
}

/// `h` proves what the `matches!` says, and nothing of a local that has the
/// name of a binding.
#[test]
fn a_named_matches_states_no_more_than_its_guard() {
    for (condition, body, code) in [
        (
            "matches!(o, Option::Some(k) if k < 5)",
            "let g: @(matches!(o, Option::Some(n) if n < 4)) = h;",
            "P0200",
        ),
        (
            "matches!(o, Option::Some(k) if k < 5)",
            "prove!(k < 5);",
            "P0312",
        ),
        (
            "matches!(o, Option::Some(k) if k < 5)",
            "} else { let g: @(!matches!(o, Option::Some(_))) = h;",
            "P0200",
        ),
        ("matches!(o, Option::Some(k) if small(k))", "", "P0300"),
    ] {
        let source = format!(
            "use std::option::Option;\nfn small(x: u32) -> bool {{ x < 5 }}\nfn f(o: Option<u32>, k: u32) {{ if h: {condition} {{ {body} }} }}"
        );
        let report = proverb_testkit::litmus::report(&source);
        let error = report.all().next().expect(&source);
        assert_eq!(error.code, code, "{source}: {}", error.rendered);
    }
}

#[test]
fn an_assert_form_stops_the_program_unless_its_condition_holds() {
    let source = include_str!("source-runs/assert-form.prvb");
    assert_source_returns_42(source);
    for (call, failing) in [
        ("&xs[0usize..3usize], 2usize", "&xs[0usize..3usize], 0usize"),
        ("&xs[0usize..3usize], 2usize", "&xs[0usize..3usize], 3usize"),
        ("either(9u32, 1u32)", "either(9u32, 3u32)"),
        ("neither(4u32, 5u32)", "neither(4u32, 2u32)"),
    ] {
        let failing = source.replace(call, failing);
        assert_ne!(failing, source);
        source::compare(&failing, "aborts", false);
    }
}

/// The contract of a generic function speaks of the value that its caller's
/// facts speak of, at each type (`logic.hole.fact`).
#[test]
fn a_fact_on_a_written_field_is_about_the_value_written() {
    assert_source_returns_42(include_str!("source-runs/fact-on-a-written-field.prvb"));
}

#[test]
fn a_generic_contract_is_about_the_callers_value() {
    assert_source_returns_42(include_str!("source-runs/generic-contract-at-a-type.prvb"));
}

/// What such a contract needs is still to be proved of that very value.
#[test]
fn a_generic_contract_is_about_no_other_value() {
    const NEEDS: &str = "enum Slot<R> { Empty, Held(R, u32) }\n\
        fn some<R>(o: &Option<R>) needs(@(matches!(o, Option::Some(_)))) { }\n\
        fn both<R>(a: &Option<R>, b: &Option<R>) \
        needs(@(matches!(a, Option::Some(_)) && matches!(b, Option::Some(_)))) { }\n\
        fn large<R>(s: &Slot<R>) needs(@(matches!(s, Slot::Held(_, n) if n > 3))) { }\n";
    for call in [
        "fn f(o: &Option<u32>) needs(@(o === Option::None)) { some(&o); }",
        "fn f(o: &Option<u32>, p: &Option<u32>, i: u32) needs(@(o === Option::Some(i))) { some(&p); }",
        "fn f(o: &Option<u32>, p: &Option<u32>, i: u32) needs(@(o === Option::Some(i))) { both(&o, &p); }",
        "fn f(s: &Slot<bool>, b: bool, n: u32) needs(@(s === Slot::Held(b, n)), @(n > 2)) { large(&s); }",
    ] {
        let source = format!("{NEEDS}{call}");
        let report = proverb_testkit::litmus::report(&source);
        let error = report.all().next().expect(&source);
        assert_eq!(error.code, "P0312", "{call}: {}", error.rendered);
    }
}

/// What follows `assert!(c)` knows what `c` came to and no more, and the form
/// needs the authority to stop the program (`builtin.assert`, `ops.abort`).
#[test]
fn an_assert_form_proves_only_its_condition() {
    for (source, code) in [
        (
            "fn f(a: u32, b: u32) needs(&Abort) { assert!(a < 3 || b < 3); prove!(a < 3); }",
            "P0312",
        ),
        (
            "fn f(a: u32, b: u32) needs(&Abort) { let mut a = a; assert!(a < 3 && b < 3); a = 9; prove!(a < 3); }",
            "P0312",
        ),
        (
            "fn f(a: u32, c: bool) needs(&Abort) { if c { assert!(a < 3); } prove!(a < 3); }",
            "P0312",
        ),
        ("fn f(a: u32) { assert!(a < 3); }", "P0224"),
        ("fn f(a: u32) needs(&Abort) { assert!(a); }", "P0200"),
        ("fn f(a: u32) needs(&Abort) { assert!(a === 3); }", "P0213"),
        (
            "fn f(a: u32) needs(&Abort) { assert!(a < 3, \"small\"); }",
            "P0300",
        ),
    ] {
        let report = proverb_testkit::litmus::report(source);
        let error = report.all().next().expect(source);
        assert_eq!(error.code, code, "{source}: {}", error.rendered);
    }
}

/// Structs, enums, traits and functions sized by `const` parameters.
#[test]
fn const_parameters_size_types_and_functions() {
    assert_source_returns_42(include_str!("source-runs/const-parameters.prvb"));
}

/// `ops.deref`: what the examples of `litmus-packages/deref` leave out.
#[test]
fn an_assignment_evaluates_its_value_then_the_indices_of_its_place() {
    assert_source_returns_42(include_str!("source-runs/step-order.prvb"));
}

#[test]
fn an_index_has_the_value_from_when_it_is_evaluated() {
    assert_source_returns_42(include_str!("source-runs/index-read-in-time.prvb"));
}

#[test]
fn parts_of_a_value_behind_a_step_are_places() {
    assert_source_returns_42(include_str!("source-runs/step-parts.prvb"));
}

#[test]
fn generic_code_follows_a_step_by_its_bounds() {
    assert_source_returns_42(include_str!("source-runs/step-generic.prvb"));
}

/// `ops.deref.auto`: a dot and an index go through several types, and the
/// nearest member is taken.
#[test]
fn a_dot_and_an_index_follow_any_number_of_types() {
    assert_source_returns_42(include_str!("source-runs/step-chain.prvb"));
}

#[test]
fn a_loop_s_exit_knows_what_its_condition_came_to() {
    assert_source_returns_42(include_str!("source-runs/loop-exit-results.prvb"));
}

#[test]
fn a_loop_or_branch_keeps_the_fields_it_does_not_write() {
    assert_source_returns_42(include_str!("source-runs/unwritten-fields.prvb"));
}

/// After a loop that writes one field, a fact on that field is still about
/// the value it holds.
#[test]
fn a_fact_on_the_field_a_loop_writes_is_known_after_it() {
    let source = r"
union Reg { Unset, Set(u64) }
struct Cpu { rax: Reg, rcx: Reg }
fn get(s: &Reg) -> (r: u64) needs(@(matches!(s, Reg::Set(_)))) gives(@(s === Reg::Set(r))) { loop {} }
fn dec(d: &mut Reg, x: u64) -> (r: u64) needs(@(d === Reg::Set(x)), @(0 < x)) gives(@(final!(d) === Reg::Set(r)), @(r + 1 === x)) { loop {} }
fn f(cpu: &mut Cpu, len: u64) needs(@(0 < len)) {
    cpu.rcx = Reg::Set(len);
    cpu.rax = Reg::Set(0);
    let mut n: u64 = len;
    let mut regs: @(cpu.rcx === Reg::Set(n)) = _;
    let mut e: @(0 < n) = _;
    loop {
        n = dec(&mut cpu.rcx, n);
        regs = _;
        if n == 0 { break; }
        e = _;
    }
    let _ = get(&cpu.rax);
    let _ = get(&cpu.rcx);
}
fn main() {}
";
    let report = proverb_testkit::litmus::report(source);
    let errors: Vec<_> = report.all().map(|e| e.rendered.clone()).collect();
    assert!(errors.is_empty(), "{}", errors.join("\n"));
}

/// A field that a round or a branch writes, by itself or with all of its
/// local, is a new version (`logic.version`), and nothing is known of it
/// after them.
#[test]
fn a_loop_or_branch_forgets_the_fields_it_writes() {
    const TYPES: &str = "struct P { x: u32, y: u32 } struct S { at: P, size: u32 } \
        fn set(x: &mut u32) { x = 7; } ";
    const P: &str = "let mut p = P { x: 1, y: 1 };";
    const S: &str = "let mut s = S { at: P { x: 1, y: 1 }, size: 1 };";
    for body in [
        format!("{P} for i in 0..n {{ p.y = i; }} prove!(p.y === 1);"),
        format!("{P} for i in 0..n {{ prove!(p.y === 1); p.y = i; }}"),
        format!("{P} for i in 0..n {{ p.x = i; }} prove!(p === P {{ x: 1, y: 1 }});"),
        format!("{P} for i in 0..n {{ set(&mut p.y); }} prove!(p.y === 1);"),
        format!("{P} for i in 0..n {{ p.x = i; p = P {{ x: 1, y: i }}; }} prove!(p.y === 1);"),
        format!(
            "{P} for i in 0..n {{ if i == 3 {{ p.y = 2; break; }} p.x = i; }} prove!(p.y === 1);"
        ),
        format!("{P} for i in 0..n {{ for j in 0..n {{ p.y = j; }} p.x = i; }} prove!(p.y === 1);"),
        format!("{P} if n == 3 {{ p.y = 2; }} else {{ p.x = 2; }} prove!(p.y === 1);"),
        format!(
            "{P} match n {{ 0 => {{ p.x = 2; }} 1 => {{ p.y = 2; }} _ => {{}} }} prove!(p.y === 1);"
        ),
        format!("{S} for i in 0..n {{ s.at.y = i; }} prove!(s.at.y === 1);"),
        format!(
            "{S} if n == 3 {{ s.at.x = 2; }} else {{ s.at = P {{ x: 1, y: 2 }}; }} prove!(s.at.y === 1);"
        ),
        "let mut t: (u32, u32) = (1, 1); for i in 0..n { t.1 = i; } prove!(t.1 === 1);".to_string(),
    ] {
        let source = format!("{TYPES}fn f(n: u32) {{ {body} }}");
        let report = proverb_testkit::litmus::report(&source);
        let error = report.all().next().expect(&source);
        assert_eq!(error.code, "P0312", "{source}: {}", error.rendered);
    }
}

/// What a loop's exit knows of its condition is about the values the
/// condition read, and is known only where every exit knows it
/// (`logic.facts.loop-exit`, `logic.version`).
#[test]
fn a_loop_s_exit_knows_only_its_condition() {
    const SMALL: &str = "fn small(x: u32) -> (r: bool) gives(@(r <==> x < 7)) { x < 7 }\n";
    const AT: &str = "fn f(xs: &[u32]) needs(@(0 < xs.len())) { let mut at = 0usize; \
        let mut h: @(at < xs.len()) = _; while xs[at] != 7 { at = 0; h = _; } ";
    for source in [
        format!(
            "{SMALL}fn f(n: u32) {{ let mut v = n; while !small(v) {{ if v == 9 {{ break; }} v = 0; }} prove!(v < 7); }}"
        ),
        format!(
            "{SMALL}fn f(n: u32) {{ let mut v = n; while !small(v) {{ v = 0; }} v = 9; prove!(v < 7); }}"
        ),
        format!("{AT}at = 0; h = _; prove!(xs[at] === 7); }}"),
    ] {
        let report = proverb_testkit::litmus::report(&source);
        let error = report.all().next().expect(&source);
        assert_eq!(error.code, "P0312", "{source}: {}", error.rendered);
    }
}

#[test]
fn repeated_statement_proofs_follow_the_current_result() {
    let source = include_str!("source-runs/macro-proof-bindings.prvb");
    source::compare(source, "returns 43", false);
    // The initial result now names a different proposition.
    assert_eq!(
        first_code(&source.replace("start(true)", "start(false)")),
        "P0200"
    );
    // The second comparison must not inherit the first result's proof.
    let stale = source.replace("keep($v, $p); let $p = h;", "keep($v, $p);");
    assert_eq!(first_code(&stale), "P0200");
}

#[test]
fn generated_comparisons_carry_the_current_proposition_and_proof() {
    let source = include_str!("source-runs/macro-comparison.prvb");
    source::compare(source, "returns 43", false);
    // The next step must reject a proof about a longer prefix.
    let stale = source.replace("let $prefix: Prop = $prefix && $a == $b;", "");
    assert_eq!(first_code(&stale), "P0200");
}

#[test]
fn generated_trait_contract_requires_a_written_proof_before_use() {
    let source = include_str!("source-runs/macro-trait-contract.prvb");
    source::compare(source, "returns 43", false);
    let (producer, _) = source.split_once("#[derive(build)]").unwrap();
    assert_eq!(first_code(&producer.replace(" # (answer())", "")), "P0271");
}

#[test]
fn generated_field_comparison_carries_each_fields_proof() {
    let source = include_str!("source-runs/macro-field-comparison.prvb");
    source::compare(source, "returns 43", false);
    // The logical operands must match the runtime comparison.
    let wrong = source.replace("$me.$x == $other.$x", "$me.$x == $me.$x");
    assert_eq!(first_code(&wrong), "P0200");
    let stale = source.replace("let $prefix: Prop = $prefix && $me.$x == $other.$x;", "");
    assert_eq!(first_code(&stale), "P0200");
    let missing = source.replace(
        "fn main()",
        "struct NoEq {}\n#[derive(build)] struct Missing { field: NoEq }\nfn main()",
    );
    assert_eq!(first_code(&missing), "P0272");
}

#[test]
fn some_static_bounds_follow_the_hidden_type() {
    assert_source_returns_42(include_str!("source-runs/some-static.prvb"));
}

#[test]
fn some_associated_item_follows_each_generic_instantiation() {
    assert_source_returns_42(include_str!("source-runs/some-associated.prvb"));
}

#[test]
fn trait_value_drops_its_tagged_payload_before_or_after_opening() {
    source::compare_with(
        include_str!("source-runs/any-drop.prvb"),
        "returns 42",
        false,
        |ir| {
            // The write in Drop cannot be observed after the payload dies.
            // Check the call itself so deleting it cannot pass this test.
            use proverb_erase::{Stmt, Value};
            let drops = |f: &proverb_erase::Function| {
                f.statements
                    .iter()
                    .filter(|s| {
                        matches!(s,
                            Stmt::Assign(_, Value::Call(id, args))
                            if ir.functions[*id].name.ends_with("<shared>") && args.len() == 3
                        )
                    })
                    .count()
            };
            // The generic consumer must invoke the element record inside
            // the loop, including for a zero-sized element.
            fn indirect_calls(stmts: &[Stmt], stmt: &Stmt) -> usize {
                match stmt {
                    Stmt::Block(ids) => ids
                        .iter()
                        .map(|id| indirect_calls(stmts, &stmts[id.0]))
                        .sum(),
                    Stmt::Assign(_, Value::CallPtr(..)) => 1,
                    _ => 0,
                }
            }
            for length in [1, 2] {
                let name = format!("$drop.shared<array {length}>");
                let f = ir
                    .functions
                    .iter()
                    .find(|f| f.name == name)
                    .expect("array glue");
                let loops: Vec<_> = f
                    .statements
                    .iter()
                    .filter_map(|stmt| match stmt {
                        Stmt::Loop(_, body) => {
                            Some(indirect_calls(&f.statements, &f.statements[body.0]))
                        }
                        _ => None,
                    })
                    .collect();
                assert_eq!(loops, [1], "{name}");
            }
            let mut glue: Vec<_> = ir
                .functions
                .iter()
                .filter(|f| f.name.starts_with("$drop<Any<"))
                .map(|f| {
                    (
                        drops(f),
                        f.statements
                            .iter()
                            .filter(|s| matches!(s, Stmt::Loop(..)))
                            .count(),
                    )
                })
                .collect();
            glue.sort_unstable();
            assert_eq!(
                glue,
                [(1, 0), (1, 1), (2, 0)],
                "drop each field of each unopened package"
            );
            let batch = ir
                .functions
                .iter()
                .find(|f| f.name.ends_with("::opened_batch"))
                .unwrap();
            assert_eq!(drops(batch), 1);
            assert!(batch.statements.iter().any(|s| matches!(s, Stmt::Loop(..))));
            for (name, fields) in [("::opened", 1), ("::opened_pair", 2)] {
                let opened = ir
                    .functions
                    .iter()
                    .find(|f| f.name.ends_with(name))
                    .unwrap();
                assert_eq!(drops(opened), 2 * fields, "both exits of {name}");
            }
        },
    );
}

#[test]
fn boxed_witness_dispatches_after_opening() {
    assert_source_returns_42(include_str!("source-runs/any-box.prvb"));
}

#[test]
fn trait_values_in_nested_layouts_and_inner_scopes() {
    assert_source_returns_42(include_str!("source-runs/any-nested.prvb"));
}

#[test]
fn trait_values_in_opened_aggregates() {
    assert_source_returns_42(include_str!("source-runs/any-opened.prvb"));
}

#[test]
fn trait_value_patterns_preserve_the_opened_evidence() {
    assert_source_returns_42(include_str!("source-runs/any-patterns.prvb"));
}

#[test]
fn trait_values_with_associated_outputs() {
    assert_source_returns_42(include_str!("source-runs/any-associated.prvb"));
}

#[test]
fn three_disjoint_large_locals_return_42() {
    assert_source_returns_42(include_str!("source-runs/stack-slots-three.prvb"));
}

#[test]
fn a_large_local_read_after_a_break_returns_42() {
    assert_source_returns_42(include_str!("source-runs/stack-slots-break.prvb"));
}

#[test]
fn a_large_local_read_after_a_continue_returns_42() {
    assert_source_returns_42(include_str!("source-runs/stack-slots-continue.prvb"));
}

#[test]
fn a_large_local_read_on_an_early_return_returns_42() {
    assert_source_returns_42(include_str!("source-runs/stack-slots-return.prvb"));
}

#[test]
fn a_large_local_read_after_a_question_mark_returns_42() {
    assert_source_returns_42(include_str!("source-runs/stack-slots-try.prvb"));
}

#[test]
fn large_locals_dropped_at_exits_return_42() {
    assert_source_returns_42(include_str!("source-runs/stack-slots-drop.prvb"));
}

#[test]
fn a_struct_that_holds_a_ref_states_a_fact_about_itself() {
    assert_source_returns_42(include_str!("source-runs/struct-with-a-ref-claims.prvb"));
}

#[test]
fn a_function_pointer_in_a_generic_struct_takes_one_word() {
    assert_source_returns_42(include_str!(
        "source-runs/function-pointer-in-generic-struct.prvb"
    ));
}

#[test]
fn a_method_with_its_traits_bounds_in_another_order_runs() {
    assert_source_returns_42(include_str!(
        "source-runs/member-bounds-in-another-order.prvb"
    ));
}

#[test]
fn a_method_with_one_trait_bounding_it_twice_runs() {
    assert_source_returns_42(include_str!(
        "source-runs/member-bounds-with-a-trait-twice.prvb"
    ));
}

#[test]
fn a_member_that_nothing_calls_may_need_several_permissions() {
    assert_source_returns_42(include_str!(
        "source-runs/uncalled-member-with-permissions.prvb"
    ));
}

#[test]
fn an_addition_that_saturates_stops_at_the_end_of_its_type() {
    assert_source_returns_42(include_str!("source-runs/saturating-add.prvb"));
}

#[test]
fn large_payload_enum_compares_both_tag_and_payload() {
    let variants = (0..200).map(|i| format!("V{i}(u32)")).collect::<Vec<_>>();
    assert_source_returns_42(&format!(
        "use std::logical::{{Equiv, PartialEquiv}};
#[derive(PartialEq, Eq, Model(derive(PartialEquiv, Equiv)))]
enum E {{ {} }}
fn main() -> u32 {{
    let (a, b, c, d) = (E::V7(1u32), E::V199(1u32), E::V199(1u32), E::V199(2u32));
    if b == c && a != b && c != d {{ 42 }} else {{ 1 }}
}}",
        variants.join(", ")
    ));
}

#[test]
fn closed_parameters_of_implementations_and_types_take_closed_types() {
    assert_source_returns_42(include_str!("source-runs/closed-implementations.prvb"));
}
