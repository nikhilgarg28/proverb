#[derive(Clone, Copy)]
pub struct Area {
    size: u32,
}

impl Area {
    pub fn new(size: u32) -> Area {
        Area { size }
    }

    pub fn size(&self) -> u32 {
        self.size
    }
}
