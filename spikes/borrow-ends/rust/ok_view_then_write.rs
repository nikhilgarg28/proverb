fn main(){ let mut x=5u32; let r=&mut x; let view=&mut *r; *view=41; x+=1; println!("{}",x); }
