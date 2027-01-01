from pathlib import Path
here=Path(__file__).resolve().parent
driver=(here.parent/'method-helpers/focused.py').read_text()
exec(driver[:driver.index('compile_one("outcomes-types"')])
test=td/'type-matrix'
p=td/'matrix.rs'
src=(d/'tests/types.rs').read_text().replace('include_str!("','include_str!("'+str(d/'tests')+'/')
src=src.replace('"../../','"'+str(crates)+'/')
p.write_text(src+'''
#[test]
fn matrix() {
    for entry in std::fs::read_dir("/workspace/macro-port/quote-calls/inputs").unwrap() {
        let f = entry.unwrap().path();
        let text = std::fs::read_to_string(&f).unwrap();
        let (r, checked) = after_prefix(PackageSource::from_example(&text));
        assert_eq!(r.errors(), 0, "{}", r.render());
        println!("CASE {} {}\\n{}", f.file_name().unwrap().to_str().unwrap(),checked.errors(),checked.render(&r));
    }
}
''')
compile_one("matrix",p,list(cfg["dependencies"])+['proverb_types'],test,extra+["--test","--crate-name","types"],env)
subprocess.run([test,"--test-threads=1","--exact","matrix","--nocapture"],env=env,cwd=d,check=True)
