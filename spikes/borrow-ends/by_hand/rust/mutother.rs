fn main(){let mut x=1;let c=x==1;let mut b=None; if c {b=Some(&mut x);} else {x=7;} if let Some(r)=b {*r=2} println!("{x}")}
