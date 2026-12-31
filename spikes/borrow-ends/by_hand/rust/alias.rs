fn main(){let mut x=42; let s=&mut x; *s=41; x+=1; println!("{x}")}
