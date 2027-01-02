// Memory per waiting task: an OS thread, and a Tokio task for a small chain of calls with a 1 KB buffer.
use std::time::Duration;
fn rss() -> f64 { let s = std::fs::read_to_string("/proc/self/statm").unwrap(); s.split(' ').nth(1).unwrap().parse::<f64>().unwrap() * 4096.0 }
async fn leaf(b: &mut [u8]) -> u32 { tokio::time::sleep(Duration::from_secs(3600)).await; b[0] as u32 }
async fn mid(n: u32) -> u32 { let mut b = [1u8; 1024]; b[n as usize % 1024] = 2; leaf(&mut b).await + b[1] as u32 }
async fn top(n: u32) -> u32 { mid(n).await + n }
fn work(n: u32) -> u32 { let mut b = [1u8; 1024]; b[n as usize % 1024] = 2; std::hint::black_box(&mut b); std::thread::sleep(Duration::from_secs(3600)); b[1] as u32 }
fn main() {
    let rt = tokio::runtime::Builder::new_current_thread().enable_all().build().unwrap();
    rt.block_on(async {
        let n = 100_000; let a = rss();
        for i in 0..n { tokio::spawn(top(i)); }
        tokio::time::sleep(Duration::from_millis(300)).await;
        println!("tokio task: {:.0} bytes", (rss() - a) / n as f64);
    });
    let n = 4000; let a = rss(); let mut ok = 0;
    for i in 0..n { if std::thread::Builder::new().spawn(move || work(i)).is_ok() { ok += 1; } else { break } }
    std::thread::sleep(Duration::from_millis(500));
    println!("thread: {:.0} bytes resident ({ok} threads)", (rss() - a) / ok as f64);
    std::process::exit(0);
}
