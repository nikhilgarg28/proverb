use proverb_core::chapter13 as c;
use proverb_store::terms::Store;
struct Intro;
impl c::check::Search for Intro {
    fn solve(&self, _: c::check::SearchContext<'_, '_>, st: &mut Store, _: &[(String, c::LogicalTy)], _: &c::LogicalTy) -> Option<c::Tm> {
        Some(c::terms::mk::c(st, "True.intro", &[]))
    }
}
fn main() {
    // each argument is a program, one revision after the other
    let mut st = c::new_store();
    let library = c::kernel::LibraryKernel::admit(&mut st, c::prelude()).unwrap();
    let mut live = c::check::FillingSession::new(Intro, Some(&library));
    for f in std::env::args().skip(1) {
        let mut v: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(&f).unwrap()).unwrap();
        let program: c::Program = c::terms::with_store(&mut st, || serde_json::from_value(v["program"].take()).unwrap());
        let mut program = program.after(c::prelude());
        program.share_clients();
        let (mut fresh, mut filled) = (program.clone(), program);
        let whole = c::check::check_and_fill(&mut st, &mut fresh, &Intro, Some(&library), 1);
        let got = live.check_and_fill(&mut st, &mut filled, 1).map(drop);
        println!("{} whole {:?} | live {:?} {} {}", f.rsplit('/').next().unwrap(), whole.as_ref().map_err(|e| e.to_string()), got.as_ref().map_err(|e| e.to_string()), if live.sparse() { "sparse" } else { "full" }, if whole.is_ok() == got.is_ok() { "" } else { "DIFFERENT" });
    }
}
