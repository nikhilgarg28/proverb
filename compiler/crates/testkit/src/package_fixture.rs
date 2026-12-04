//! Shared input and syntax observations for virtual package fixtures.

/// A fixture source can record an expected syntax rejection, await support,
/// or be required to parse before any semantic check can run.
pub enum SyntaxExpectation<'a> {
    Parses,
    Pending,
    Rejects(&'a str),
}

#[derive(Debug, PartialEq, Eq)]
pub enum SyntaxObservation {
    Parsed,
    Pending,
    RejectedAsExpected,
}

/// Check syntax only. A successful parse never decides a package verdict.
pub fn observe_syntax(
    source: &str,
    expectation: SyntaxExpectation<'_>,
) -> Result<SyntaxObservation, String> {
    let parsed = proverb_syntax::parse(source);
    let diagnostic = parsed.diags.first().map(|d| d.message.as_str());
    match (expectation, diagnostic) {
        (SyntaxExpectation::Parses, None) => Ok(SyntaxObservation::Parsed),
        (SyntaxExpectation::Parses, Some(message)) => Err(format!("does not parse: {message}")),
        (SyntaxExpectation::Pending, Some(_)) => Ok(SyntaxObservation::Pending),
        (SyntaxExpectation::Pending, None) => Err("now parses; remove its unparsed entry".into()),
        (SyntaxExpectation::Rejects(_), None) => {
            Err("parses, and the case expects a syntax error".into())
        }
        (SyntaxExpectation::Rejects(expected), Some(message)) if !message.contains(expected) => {
            Err(format!(
                "the syntax error is `{message}`, not one containing `{expected}`"
            ))
        }
        (SyntaxExpectation::Rejects(_), Some(_)) => Ok(SyntaxObservation::RejectedAsExpected),
    }
}
