from pathlib import Path
here=Path(__file__).resolve().parent
body=r'''
#[test]
fn matrix() {
    let (std, types) = prefix();
    for entry in std::fs::read_dir("/workspace/macro-port/quote-calls/bounds/inputs").unwrap() {
        let f = entry.unwrap().path();
        let text = std::fs::read_to_string(&f).unwrap();
        let mut session = proverb_resolve::ResolutionSession::default();
        let (r, _) = session.resolve(std, live_module(&text), 1);
        assert_eq!(r.errors(), 0, "{}", r.render());
        let (checked, _) = check_for_export(types, &r, 1, std.target(), None);
        println!("CASE {} {}\n{}", f.file_name().unwrap().to_str().unwrap(),checked.errors(),checked.render(&r));
    }
}
'''
script=(here.parent/'method-helpers/suite.py').read_text().replace("td/'suite'","td/'matrix'").replace("    libraries[","    with (project/'macro_members.rs').open('a') as file:file.write(body)\n    libraries[").replace('test,"--test-threads=1"', 'test,"--exact","matrix","--test-threads=1"')
exec(script)
