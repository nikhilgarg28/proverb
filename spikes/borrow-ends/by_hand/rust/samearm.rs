fn main(){let mut x=1;let c=x==1;let mut b=None; if c {x=42;b=Some(&x);} if let Some(r)=b {println!("{r}")}}
