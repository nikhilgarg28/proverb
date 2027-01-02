import re
for p in ('std/iter/api.prvb','std/iter/body.prvb'):
    s=open(p).read()
    s=re.sub(r'(\) -> Iter<Zip<I, A, J, J::Item, \(A, J::Item\), TuplePair>, \(A, J::Item\)>)(;| \{)',r'\1 where J::Item: Discard\2',s)
    s=re.sub(r'(        Zip<I, A, J, J::Item, \(A, J::Item\), TuplePair>,\n        \(A, J::Item\),\n    >)(;| \{)',r'\1 where J::Item: Discard\2',s)
    s=s.replace('<A as Iterator>::Item>\n    where A: Iterator','<A as Iterator>::Item>\n    where A: Iterator, <A as Iterator>::Item: Discard')
    s=re.sub(r'(        FlatMap<I, A, F, F::Output, <F::Output as Iterator>::Item>,\n        <F::Output as Iterator>::Item,\n    >)(;| \{)',r'\1 where <F::Output as Iterator>::Item: Discard\2',s)
    s=re.sub(r'(fn (?:sum|product)_items<[^\n]*-> Option<S>)\n',r'\1\n    where I::Item: Discard\n',s)
    s=re.sub(r'(fn count_items<[^\n]*?-> Option<usize>) needs',r'\1 where I::Item: Discard needs',s)
    s=re.sub(r'(fn try_rfold<.*?where R: Fallible<B>)',r'\1, <Self as Iterator>::Item: Discard',s,flags=re.S)
    s=re.sub(r'(fn rfind\([^\n]*\n)',r'\1    where <Self as Iterator>::Item: Discard\n',s)
    open(p,'w').write(s)
