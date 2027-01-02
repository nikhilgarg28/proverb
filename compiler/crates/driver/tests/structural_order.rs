//! Structural recursion in an order different from the written matches.
#[path = "common/workspace.rs"]
mod workspace;
use workspace::Workspace;

const CHAIN: &str = "#[derive(Logical)] enum Chain { End, Link(bool, Chain) }";

fn program(n: usize, reverse: bool) -> String {
    let names: Vec<_> = "xyzuvwp".chars().take(n).map(|c| c.to_string()).collect();
    let mut body = "true".to_owned();
    for j in 0..n {
        let i = if reverse { j } else { n - 1 - j };
        let x = &names[i];
        let mut args = names.clone();
        args[i] = format!("t{x}");
        if i + 1 < n {
            args[i + 1] = format!("Chain::Link(true, {})", names[i + 1]);
        }
        body = format!(
            "match {x} {{ Chain::End => {body}, Chain::Link(_, t{x}) => f({}), }}",
            args.join(", ")
        );
    }
    let params = names
        .iter()
        .map(|x| format!("{x}: Chain"))
        .collect::<Vec<_>>()
        .join(", ");
    format!("{CHAIN}\nlogic fn f({params}) -> bool {{ {body} }}\n")
}

#[test]
fn reversed_matches_share_the_remaining_body() {
    let w = Workspace::new();
    let size = |n, reverse| {
        w.write("order.prvb", program(n, reverse));
        let output = w.run(&["elab", "--core", "order.prvb"]);
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        output.stdout.len()
    };
    let [a, b, c] = [3, 5, 7].map(|n| {
        let forward = size(n, false);
        let reversed = size(n, true);
        eprintln!("{n} parameters, {forward} bytes forward, {reversed} reversed");
        assert!(forward > 0);
        reversed
    });
    // Arguments and recursor types cost quadratic space. Copying the
    // remaining body into both constructors quadrupled each increment.
    assert!(a < b && b < c && c - b <= 3 * (b - a), "{a}, {b}, {c}");
}

#[test]
fn nested_direct_fields_count_as_descent() {
    let w = Workspace::new();
    let source = format!(
        "{CHAIN}\nlogic fn f(x: Chain) -> bool {{
        match x {{
            Chain::End => true,
            Chain::Link(_, Chain::End) => false,
            Chain::Link(_, Chain::Link(_, t)) => f(t),
        }}
    }}"
    );
    for (arg, decreasing) in [("t", true), ("x", false)] {
        w.write("nested.prvb", source.replace("f(t)", &format!("f({arg})")));
        let output = w.run(&["elab", "--core", "nested.prvb"]);
        let error = String::from_utf8_lossy(&output.stderr);
        eprintln!("f({arg}) {error}");
        if decreasing {
            // Nested patterns on refined parameters may still lack a
            // lowering. They must not report an impossible order.
            assert!(
                output.status.success() || error.contains("P0300"),
                "{error}"
            );
            assert!(!error.contains("P0312"), "{error}");
        } else {
            assert!(
                !output.status.success() && error.contains("P0312"),
                "{error}"
            );
        }
    }
}

#[test]
fn repeated_matches_choose_the_right_fields_and_recursive_result() {
    let w = Workspace::new();
    let source = include_str!("../../../../litmus/types-logical/repeated-match-field.accept.prvb");
    for (field, expected) in [("On", true), ("Off", false)] {
        let call = format!("g(Flag::Off, L::Cons(Flag::{field}, L::Nil))");
        for answer in [true, false] {
            w.write(
                "field.prvb",
                format!("{source}\nlogic fn test() -> @(unfold!({call}) === {answer}) {{ _ }}\n"),
            );
            let output = w.run(&["check", "field.prvb"]);
            let error = String::from_utf8_lossy(&output.stderr);
            assert_eq!(
                output.status.success(),
                expected == answer,
                "{call} === {answer}, {error}"
            );
            if expected != answer {
                assert!(error.contains("P0312"), "{error}");
            }
        }
    }
}
