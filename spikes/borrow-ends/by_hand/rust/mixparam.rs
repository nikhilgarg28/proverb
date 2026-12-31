fn p<'a>(a:&'a u32,b:&'a u32)->Option<&'a u32>{Some(if a>b{a}else{b})} fn f<'a>(n:&'a u32)->u32{let l=7; *p(n,&l).unwrap()} fn main(){f(&1);}
