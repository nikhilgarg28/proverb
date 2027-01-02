p='crates/types/src/readings.rs'; s=open(p).read()
a="    out.dedup_by_key(|r| (r.span.start, r.span.end, r.form));\n    out\n}"
assert s.count(a)==1
s=s.replace(a,"""    out.dedup_by_key(|r| (r.span.start, r.span.end, r.form));
    if let Ok(log) = std::env::var("PROVERB_FIXLOG") {
        use std::io::Write;
        let text: &str = &resolved.world.file(f.file).text;
        let mut lines = String::new();
        let whole = text;
        let map = resolved.world.file(f.file).text.map();
        for r in &out {
            for (span, new) in &r.edits {
                let mut text = whole;
                let mut span = *span;
                if let Some(map) = map {
                    text = resolved.world.file(f.file).text.physical().unwrap_or(whole);
                    let near = Span::new(span.start, (span.start + 1).max(span.end));
                    let Some(at) = map.editable(near, text) else { continue };
                    span = Span::new(at.start, at.start + (span.end - span.start));
                }
                let (a, b) = (span.start as usize, span.end as usize);
                let from = text[..a].char_indices().rev().nth(200).map_or(0, |(i, _)| i);
                let to = text[b..].char_indices().nth(200).map_or(text.len(), |(i, _)| b + i);
                lines += &format!("{:?}\\t{:?}\\t{:?}\\t{:?}\\n", &text[from..a], &text[a..b], &text[b..to], new);
            }
        }
        if let Ok(mut f) = std::fs::OpenOptions::new().create(true).append(true).open(log) {
            let _ = f.write_all(lines.as_bytes());
        }
    }
    out
}""")
open(p,'w').write(s)
