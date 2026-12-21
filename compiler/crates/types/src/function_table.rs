//! Function headers are immutable across a validated body revision.
//! Resolve declaration-relative positions when a caller asks for the
//! signature. Bulk iteration and serialization still see current spans.
use crate::items::FnSig;
use crate::record::{FnKey, Table};
use proverb_resolve::FileId;
use proverb_resolve::positions::{Anchored, Positions};
use proverb_syntax::{Span, Tree};
use std::ops::{Deref, DerefMut, Index, IndexMut};

use std::sync::{Arc, OnceLock};

type Rows = Table<FnSig, FnKey>;

#[derive(Clone, Default, serde::Deserialize)]
#[serde(transparent)]
pub struct Functions {
    rows: Rows,
    #[serde(skip)]
    view: Option<Arc<View>>,
}

struct View {
    positions: Positions<FnSig>,
    all: OnceLock<Rows>,
}
impl Anchored for FnSig {
    fn location(&self) -> (FileId, u32) {
        (self.file, self.node)
    }
    fn translate(&mut self, shift: impl Fn(Span) -> Span) {
        self.name_span = shift(self.name_span);
        self.ret_span = self.ret_span.map(&shift);
        for p in &mut self.params {
            p.span = shift(p.span);
        }
        for n in &mut self.needs {
            n.span = shift(n.span);
        }
    }
}

impl Functions {
    pub(crate) fn base(&self) -> &Rows {
        &self.rows
    }

    pub(crate) fn project(
        &mut self,
        anchors: Arc<Vec<u32>>,
        file: FileId,
        tree: Tree,
        filled: &[(usize, usize)],
        change: proverb_resolve::Displacement,
    ) -> Option<()> {
        // Filled defaults can refer to another file. Their sites follow
        // their own file independently of the function's start.
        for &(i, j) in filled {
            let d = &mut self.rows.get_mut(i)?.filled[j];
            d.at = change.project(d.at)?;
        }
        let positions = Positions::advance(
            self.view.as_ref().map(|v| &v.positions),
            anchors,
            file,
            tree,
        );
        self.view = Some(Arc::new(View {
            positions,
            all: OnceLock::new(),
        }));
        Some(())
    }

    /// Counters for the live work gate. A bulk read is significant
    /// even if every declaration happened to keep its old position.
    pub fn position_work(&self) -> (usize, bool) {
        self.view.as_ref().map_or((0, false), |v| {
            (v.positions.translated(), v.all.get().is_some())
        })
    }

    pub fn len(&self) -> usize {
        self.rows.len()
    }
    pub fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }
    pub fn get(&self, i: usize) -> Option<&FnSig> {
        let f = self.rows.get(i)?;
        let Some(view) = &self.view else {
            return Some(f);
        };
        Some(view.positions.get(i, f))
    }
}

impl Index<usize> for Functions {
    type Output = FnSig;
    fn index(&self, i: usize) -> &FnSig {
        self.get(i).expect("function index")
    }
}
impl IndexMut<usize> for Functions {
    fn index_mut(&mut self, i: usize) -> &mut FnSig {
        &mut self.deref_mut()[i]
    }
}
impl Deref for Functions {
    type Target = Rows;
    fn deref(&self) -> &Rows {
        let Some(v) = &self.view else {
            return &self.rows;
        };
        v.all.get_or_init(|| {
            let mut all = self.rows.clone();
            for (i, f) in self.rows.unrecorded().iter().enumerate() {
                let moved = v.positions.get(i, f);
                if !std::ptr::eq(f, moved) {
                    all[i] = moved.clone();
                }
            }
            all
        })
    }
}
impl DerefMut for Functions {
    fn deref_mut(&mut self) -> &mut Rows {
        if self.view.is_some() {
            self.rows = Functions::deref(self).clone();
            self.view = None;
        }
        &mut self.rows
    }
}
impl serde::Serialize for Functions {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        self.deref().serialize(s)
    }
}
impl<'a> IntoIterator for &'a Functions {
    type Item = &'a FnSig;
    type IntoIter = <&'a Rows as IntoIterator>::IntoIter;
    fn into_iter(self) -> Self::IntoIter {
        self.deref().into_iter()
    }
}
impl<'a> IntoIterator for &'a mut Functions {
    type Item = &'a mut FnSig;
    type IntoIter = <&'a mut Rows as IntoIterator>::IntoIter;
    fn into_iter(self) -> Self::IntoIter {
        self.deref_mut().into_iter()
    }
}
impl IntoIterator for Functions {
    type Item = FnSig;
    type IntoIter = <Rows as IntoIterator>::IntoIter;
    fn into_iter(mut self) -> Self::IntoIter {
        self.deref_mut();
        self.rows.into_iter()
    }
}
