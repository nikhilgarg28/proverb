//! `#[proverb::needs(..)]` says which permissions a call of a Rust function needs
//! from Proverb. It changes nothing for Rust: it adds a line to the function's
//! documentation, which the bridge reads.
use proc_macro::{Delimiter, Group, Ident, Literal, Punct, Spacing, Span, TokenStream, TokenTree};

const ROOTS: [&str; 7] = ["Rust", "Abort", "Heap", "Globals", "Spawn", "Deadlock", "Suspend"];

/// ```ignore
/// #[proverb::needs(Heap, why = "only counts words")]   // less than all of `Rust`
/// #[proverb::needs(why = "reads one field")]           // nothing
/// #[proverb::needs(Rust, Suspend)]                     // may wait for long
/// ```
///
/// Less than `Rust` is a claim that nothing checks, so it needs a reason.
#[proc_macro_attribute]
pub fn needs(list: TokenStream, item: TokenStream) -> TokenStream {
    match read(list) {
        Ok(line) => [
            TokenTree::Punct(Punct::new('#', Spacing::Alone)),
            TokenTree::Group(Group::new(Delimiter::Bracket, TokenStream::from_iter([
                TokenTree::Ident(Ident::new("doc", Span::call_site())),
                TokenTree::Punct(Punct::new('=', Spacing::Alone)),
                TokenTree::Literal(Literal::string(&line)),
            ]))),
        ].into_iter().chain(item).collect(),
        // the function stays, so that this is the only error
        Err((at, says)) => {
            let error: TokenStream = format!("::core::compile_error!{{{says:?}}}").parse().unwrap();
            error.into_iter().map(|mut t| { t.set_span(at); t }).chain(item).collect()
        }
    }
}

fn read(list: TokenStream) -> Result<String, (Span, String)> {
    let (mut roots, mut why) = (Vec::new(), None);
    let mut tokens = list.into_iter().peekable();
    while let Some(t) = tokens.next() {
        let at = t.span();
        let name = t.to_string();
        if name == "why" {
            let text = match (tokens.next(), tokens.next()) {
                (Some(TokenTree::Punct(p)), Some(TokenTree::Literal(l))) if p.as_char() == '=' => l.to_string(),
                _ => String::new(),
            };
            match text.strip_prefix('"').and_then(|t| t.strip_suffix('"')) {
                Some(t) if !t.trim().is_empty() && !t.contains('\\') => why = Some(t.to_string()),
                _ => return Err((at, "write the reason as `why = \"..\"`, without escapes".into())),
            }
        } else if !ROOTS.contains(&name.as_str()) {
            return Err((at, format!("`{name}` is no permission that a Rust function can need. There are {}", ROOTS.join(", "))));
        } else if roots.contains(&name) {
            return Err((at, format!("`{name}` is there twice")));
        } else {
            roots.push(name);
        }
        match tokens.next() {
            None => {}
            Some(TokenTree::Punct(p)) if p.as_char() == ',' => {}
            Some(t) => return Err((t.span(), "expected a comma".into())),
        }
    }
    let all = roots.iter().any(|r| r == "Rust");
    if !all && why.is_none() {
        return Err((Span::call_site(), "this claims that the function needs less than `Rust`. Nothing checks that, so say why: `why = \"..\"`".into()));
    }
    if all && roots.iter().any(|r| r != "Rust" && r != "Suspend") {
        return Err((Span::call_site(), "`Rust` has all of these but `Suspend`".into()));
    }
    Ok(format!("Proverb: needs({}){}", roots.join(", "), why.map_or(String::new(), |w| format!(" because {w}"))))
}
