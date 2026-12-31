fn main(){let mut x=1;let y=2;let mut r=&x; println!("{r}"); r=&y; x=5; println!("{r}{x}")}
