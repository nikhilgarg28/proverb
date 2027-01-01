//! A sequence is a graph of constructor calls. Its elements depend on
//! the category of the splice. Its order and work bound do not.
#[derive(Debug, Clone, Copy)]
pub enum Piece<T> {
    Empty,
    Append(u32, u32),
    One(T),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SequenceError {
    Invalid,
    Exhausted,
}

/// Visit only the chosen result. A shared subtree contributes once for
/// each occurrence. The caller shares the placement budget with the
/// work that consumes each element, including any nested sequences.
pub struct Sequence {
    pending: Vec<u32>,
}

impl Sequence {
    pub fn new(result: u32) -> Self {
        Self {
            pending: vec![result],
        }
    }

    pub fn next_piece<T>(
        &mut self,
        remaining: &mut usize,
        mut read: impl FnMut(u32) -> Option<Piece<T>>,
    ) -> Result<Option<T>, SequenceError> {
        while let Some(at) = self.pending.pop() {
            *remaining = remaining.checked_sub(1).ok_or(SequenceError::Exhausted)?;
            match read(at).ok_or(SequenceError::Invalid)? {
                Piece::Empty => {}
                Piece::One(value) => return Ok(Some(value)),
                Piece::Append(left, right) if left < at && right < at => {
                    self.pending.push(right);
                    self.pending.push(left);
                }
                Piece::Append(..) => return Err(SequenceError::Invalid),
            }
        }
        Ok(None)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn selection_order_and_sharing() {
        let pieces = [
            Piece::One('a'),
            Piece::One('b'),
            Piece::Append(1, 0),
            Piece::Append(2, 2),
            Piece::Append(99, 99),
        ];
        let mut seq = Sequence::new(3);
        let mut remaining = 7;
        let mut values = String::new();
        while let Some(c) = seq
            .next_piece(&mut remaining, |i| pieces.get(i as usize).copied())
            .unwrap()
        {
            values.push(c);
        }
        assert_eq!(values, "baba");
        assert_eq!(remaining, 0);
    }

    #[test]
    fn rejects_invalid_edges_and_bounds_work_even_on_empty_results() {
        for bad in [None, Some(Piece::Append(1, 0)), Some(Piece::Append(0, 2))] {
            assert_eq!(
                Sequence::new(1).next_piece::<()>(&mut 1, |_| bad),
                Err(SequenceError::Invalid)
            );
        }
        let mut seq = Sequence::new(30);
        let mut remaining = 100;
        let expansion = seq.next_piece::<()>(&mut remaining, |i| {
            Some(if i == 0 {
                Piece::Empty
            } else {
                Piece::Append(i - 1, i - 1)
            })
        });
        assert_eq!(expansion, Err(SequenceError::Exhausted));
        assert_eq!(remaining, 0);
    }
}
