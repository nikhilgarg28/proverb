#[derive(Clone, Copy)]
pub struct Area {
    size: u32,
}

impl Area {
    pub(crate) fn new(size: u32) -> Area {
        Area { size }
    }

    pub(crate) fn size(&self) -> u32 {
        self.size
    }
}
