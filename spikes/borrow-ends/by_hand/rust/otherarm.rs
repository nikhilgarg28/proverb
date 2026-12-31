fn main(){let mut x=42;let c=x==41;let mut b=None; if c {b=Some(&x);} else {x=7;} if let Some(r)=b {println!("{r}")}}
