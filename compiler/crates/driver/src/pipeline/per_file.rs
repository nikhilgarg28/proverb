//! What a stage reads from each file of a program. A session keeps it for
//! each file that is the same in the next revision.
use proverb_resolve::{BodyRevision, File, Resolved};
use std::collections::VecDeque;

pub(crate) struct PerFile<T> {
    /// The revision of the program that the rows are of, if it has one.
    of: Option<BodyRevision>,
    rows: Vec<Row<T>>,
    /// Whether a value is another one since the last update that succeeded.
    changed: bool,
}

struct Row<T> {
    tree: proverb_syntax::Tree,
    text: proverb_syntax::SourceText,
    module: Vec<String>,
    value: T,
}

impl<T> Default for PerFile<T> {
    fn default() -> Self {
        Self {
            of: None,
            rows: vec![],
            changed: true,
        }
    }
}

impl<T: PartialEq> PerFile<T> {
    /// Read the files that are other ones now. What `read` finds must depend
    /// on the file and the path of its module alone. Whether any value is
    /// another one than after the last update.
    pub fn update<E>(
        &mut self,
        resolved: &Resolved,
        mut read: impl FnMut(usize, &File) -> Result<T, E>,
    ) -> Result<bool, E> {
        let world = &resolved.world;
        let path = |file: &File| &world.module(file.module).path;
        let same = |row: &Row<T>, file: &File| {
            row.tree.shares_nodes(&file.parsed.tree)
                && row.text.same(&file.text)
                && row.module == *path(file)
        };
        let moved = self.rows.len() != world.files.len();
        self.changed |= moved;
        // Files keep their order. One that is new or gone moves the others.
        let mut old: VecDeque<_> = if moved {
            std::mem::take(&mut self.rows).into()
        } else {
            VecDeque::new()
        };
        let now = resolved.body_revision();
        let last = self.of.take();
        let known = now.zip(last.as_ref()).filter(|_| !moved);
        let files: Vec<usize> = match known.and_then(|(now, last)| now.files_since(last)) {
            Some(files) => files.iter().map(|file| file.0 as usize).collect(),
            None => (0..world.files.len()).collect(),
        };
        if cfg!(debug_assertions) {
            for (i, (row, file)) in self.rows.iter().zip(&world.files).enumerate() {
                assert!(same(row, file) || files.contains(&i), "{}", file.path);
            }
        }
        for i in files {
            let file = &world.files[i];
            let kept = old.iter().position(|row| same(row, file));
            if let Some(row) = kept.and_then(|at| old.remove(at)) {
                self.rows.push(row);
                continue;
            }
            if self.rows.get(i).is_some_and(|row| same(row, file)) {
                continue;
            }
            let row = Row {
                value: read(i, file)?,
                tree: file.parsed.tree.clone(),
                text: file.text.clone(),
                module: path(file).clone(),
            };
            match self.rows.get_mut(i) {
                Some(old) => {
                    self.changed |= old.value != row.value;
                    *old = row;
                }
                None => self.rows.push(row),
            }
        }
        self.of = now.cloned();
        Ok(std::mem::replace(&mut self.changed, false))
    }

    pub fn values(&self) -> impl Iterator<Item = &T> {
        self.rows.iter().map(|row| &row.value)
    }
}
