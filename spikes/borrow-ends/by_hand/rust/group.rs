fn p<'a>(a:&'a u32,b:&'a u32)->Option<&'a u32>{Some(a)} fn main(){let x=1; let mut y=2; let r=&x; {let q=p(r,&y); println!("{q:?}");} y=3; println!("{r}{y}")}
