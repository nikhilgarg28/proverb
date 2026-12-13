//! Run from this study directory. Pass a directory to also export the images.
mod bench;
mod encode;
mod fixtures;
mod format;
mod owned;
#[cfg(test)]
mod tests;

use anyhow::{Context, Result, ensure};
use format::Image;
use std::{env, fs, path::PathBuf};

fn main() -> Result<()> {
    let export = env::args_os().nth(1).map(PathBuf::from);
    let samples = env::var("SAMPLES")
        .unwrap_or_else(|_| "51".into())
        .parse::<usize>()?;
    println!("fixture,sample,phase,repetitions,elapsed_ns,thread_ns");
    for name in ["flat", "normalmix", "full750"] {
        let source = fixtures::source(name);
        let p = fixtures::compile(source.clone())?;
        let hot = encode::image(&p)?;
        let cold = encode::names(&p)?;
        Image::open(&hot)
            .and_then(|i| i.valid())
            .context("invalid image")?;
        let restored = owned::decode(&hot, &cold).context("decode failed")?;
        ensure!(p == restored, "IR changed in round trip");
        proverb_codegen::verify(&restored, 1).map_err(anyhow::Error::msg)?;
        let count: usize = p.functions.iter().map(|f| f.statements.len()).sum();
        eprintln!(
            "{name}: {} functions, {count} statements, {} main + {} names, {} Postcard bytes. Round trip and IR verification passed.",
            p.functions.len(),
            hot.len(),
            cold.len(),
            postcard::to_allocvec(&p)?.len()
        );
        if let Some(dir) = &export {
            let path = dir.join(name);
            fs::create_dir_all(path.join("src"))?;
            fs::write(path.join("src/lib.prvb"), source)?;
            fs::write(path.join("Proverb.toml"), "[package]\nname = \"bench\"\n")?;
            fs::write(path.join("dump.json"), serde_json::to_vec(&p)?)?;
            fs::write(dir.join(format!("{name}.pir")), &hot)?;
            fs::write(dir.join(format!("{name}.names")), &cold)?;
        }
        if samples > 0 {
            bench::measure(name, &p, &hot, &cold, samples)?;
        }
    }
    Ok(())
}
