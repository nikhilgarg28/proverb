from pathlib import Path
def patch(file,old,new):
 p=Path(file+'.rs')
 s=p.read_text()
 assert old in s,old
 p.write_text(s.replace(old,new))
patch('declaring_calls','#[derive(Default, Clone)]\npub(crate) struct Closure','''/// Keep dispatch separate from the public call list. Imports and template
/// users still refer to the declared member. Only the declaring closure
/// follows its selected body, and a default still uses the declaration.
#[derive(Default, Clone, PartialEq, Eq)]
pub(crate) struct Dispatch(Box<[(u32, FnId, FnId)]>);

impl Dispatch {
    pub(crate) fn collect<'a>(
        sigs: &Sigs,
        calls: impl Iterator<Item = (u32, FnId, Option<&'a [crate::check::CallImpl]>)>,
    ) -> Self {
        let mut selected = Vec::new();
        for (site, member, evidence) in calls {
            let decl = &sigs.fns[member.0 as usize];
            let Some(owner) = decl.trait_owner else { continue };
            let Some([crate::check::CallImpl::Impl { id, .. }, ..]) = evidence else { continue };
            let imp = &sigs.impls[id.0 as usize];
            if !matches!(imp.interface, Some((Def::Item(key), _)) if key == owner) {
                continue;
            }
            if let Some(&body) = imp.methods.iter().find(|f| sigs.fns[f.0 as usize].name == decl.name) {
                selected.push((site, member, body));
            }
        }
        selected.sort_unstable_by_key(|&(site, member, _)| (site, member.0));
        Self(selected.into_boxed_slice())
    }

    pub(crate) fn resolve(&self, site: u32, member: FnId) -> FnId {
        self.0.binary_search_by_key(&(site, member.0), |&(n, f, _)| (n, f.0))
            .map_or(member, |i| self.0[i].2)
    }
}

#[derive(Default, Clone)]
pub(crate) struct Closure''')
patch('declaring_calls','    reads: FastMap<FnId, u32>,','    reads: FastMap<FnId, u32>,\n    dispatch: FastMap<FnId, Dispatch>,')
patch('declaring_calls','pub(crate) fn record(&mut self, f: FnId, at: Option<u32>) {','''pub(crate) fn record(&mut self, f: FnId, at: Option<u32>, dispatch: Dispatch) {
        if !dispatch.0.is_empty() {
            Arc::make_mut(self.0.get_or_insert_with(Default::default)).dispatch.insert(f, dispatch);
        }''')
patch('declaring_calls','        old: &[(u32, FnId)],','        dispatch: Dispatch,\n        old: &[(u32, FnId)],')
patch('declaring_calls','let changed = data.reads.get(&f).copied() != at;', '''let changed = data.reads.get(&f).copied() != at ||
            data.dispatch.get(&f).map_or(!dispatch.0.is_empty(), |prior| *prior != dispatch);''')
patch('declaring_calls','            if let Some(node) = at {','''            if dispatch.0.is_empty() {
                state.dispatch.remove(&f);
            } else {
                state.dispatch.insert(f, dispatch);
            }
            if let Some(node) = at {''')
patch('declaring_calls','            for &(_, g) in calls(i) {','''            let dispatch = data.dispatch.get(&f);
            for &(site, member) in calls(i) {
                let g = dispatch.map_or(member, |d| d.resolve(site, member));''')
patch('lib','found.result.generated_read,','found.result.generated_read,\n                    std::mem::take(&mut found.result.dispatch),')
patch('lib','declaring.record(FnId(i as u32), r.generated_read);','declaring.record(FnId(i as u32), r.generated_read, r.dispatch);')
patch('check','    pub(crate) generated_read: Option<u32>,','    pub(crate) generated_read: Option<u32>,\n    pub(crate) dispatch: crate::declaring_calls::Dispatch,')
patch('check','        let generated_read = crate::declaring_calls::first_read(','''        let dispatch = if self.cx.module_template || !self.cx.sigs.declaring_methods.is_empty() || !self.cx.sigs.declaring_helpers().is_empty() {
            crate::declaring_calls::Dispatch::collect(self.cx.sigs, calls.iter().zip(&call_impls).map(|((n,f,_),proof)| (*n,*f,proof.as_deref())))
        } else { Default::default() };
        let generated_read = crate::declaring_calls::first_read(''')
patch('check','            generated_read,','            generated_read,\n            dispatch,')
patch('replay','    generated_read: Option<u32>,','    generated_read: Option<u32>,\n    dispatch: crate::declaring_calls::Dispatch,')
patch('replay','            generated_read: result.generated_read,','            generated_read: result.generated_read,\n            dispatch: result.dispatch.clone(),')
patch('replay','            generated_read: self.generated_read,','            generated_read: self.generated_read,\n            dispatch: self.dispatch.clone(),')
patch('replay','            && self.generated_read == fresh.generated_read','            && self.generated_read == fresh.generated_read\n            && self.dispatch == fresh.dispatch')
patch('replay','    let generated_read = crate::declaring_calls::first_read(','''    let dispatch = if !sigs.declaring_methods.is_empty() || !sigs.declaring_helpers().is_empty() {
        crate::declaring_calls::Dispatch::collect(sigs,calls.iter().map(|(&n,c)| (n,c.function,c.impls.as_deref())))
    } else { Default::default() };
    let generated_read = crate::declaring_calls::first_read(''')
patch('replay','        generated_read,','        generated_read,\n        dispatch,')
for f in ['items/declaring','items/declaring/registrations']:
 patch(f,'f.file, &result.callees)','f.file, &result.callees, &result.dispatch)')
patch('items/declaring','calls: &[(u32, FnId)]) -> Vec<FnId>','calls: &[(u32, FnId)], dispatch: &crate::declaring_calls::Dispatch) -> Vec<FnId>')
patch('items/declaring','for &(_, callee) in calls {','for &(site, member) in calls {\n        let callee = dispatch.resolve(site, member);')
