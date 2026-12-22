#[derive(Clone)]
struct Parcel(u32);

fn main() {
    let source = [1, 2, 3, 4, 5].map(Parcel);
    for lo in 0..=5 {
        for hi in lo..=5 {
            let mut data = [11, 22, 33, 44, 55].map(Parcel);
            data[lo..hi].clone_from_slice(&source[lo..hi]);
            print!("generated_case {lo} {hi}");
            for x in &data {
                print!(" {}", x.0);
            }
            let mut calls = 0u32;
            data[lo..hi].fill_with(|| {
                calls = calls.wrapping_add(1);
                Parcel(calls)
            });
            for x in &data {
                print!(" {}", x.0);
            }
            print!(" {calls}");
            data[lo..hi].fill(Parcel(42));
            for x in &data {
                print!(" {}", x.0);
            }
            println!();
        }
    }
}
