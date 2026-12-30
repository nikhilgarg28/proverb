//! The checked revision owns its current declaration and body positions.
//! Even a sparse replay supplies its own directory. Never carry an older
//! order forward with the incremental specialization graph.
use super::c;

impl<'p> super::Cx<'p> {
    pub(super) fn fn_id(&self, name: &str) -> Option<usize> {
        Some(self.functions.positions(name)?.0)
    }

    pub(super) fn declared_body(&self, name: &str) -> Option<c::Reading<'p>> {
        Some(self.p.bodies.read(self.body_slot(name)?))
    }

    pub(super) fn body_slot(&self, name: &str) -> Option<usize> {
        self.functions.positions(name)?.1
    }
}
