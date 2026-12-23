//! Library entry points for the stream benchmark only.
use miniz_oxide::{
    deflate::core as enc,
    inflate::{TINFLStatus, core as dec},
};
use serde::de::{self, DeserializeSeed, Deserializer, MapAccess, SeqAccess, Visitor};
use std::{fmt, slice};

struct Tape<'a> {
    bytes: &'a mut [u8],
    len: usize,
}

impl Tape<'_> {
    fn push<E: de::Error>(&mut self, b: u8) -> Result<(), E> {
        *self
            .bytes
            .get_mut(self.len)
            .ok_or_else(|| E::custom("tape full"))? = b;
        self.len += 1;
        Ok(())
    }
}

impl<'de> DeserializeSeed<'de> for &mut Tape<'_> {
    type Value = ();
    fn deserialize<D: Deserializer<'de>>(self, d: D) -> Result<(), D::Error> {
        d.deserialize_any(self)
    }
}

impl<'de> Visitor<'de> for &mut Tape<'_> {
    type Value = ();
    fn expecting(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str("a JSON value")
    }
    fn visit_unit<E: de::Error>(self) -> Result<(), E> {
        self.push(b'n')
    }
    fn visit_str<E: de::Error>(self, _: &str) -> Result<(), E> {
        self.push(b'"')
    }
    fn visit_bool<E: de::Error>(self, b: bool) -> Result<(), E> {
        self.push(if b { b't' } else { b'f' })
    }
    fn visit_i64<E: de::Error>(self, _: i64) -> Result<(), E> {
        self.push(b'0')
    }
    fn visit_u64<E: de::Error>(self, _: u64) -> Result<(), E> {
        self.push(b'0')
    }
    fn visit_f64<E: de::Error>(self, _: f64) -> Result<(), E> {
        self.push(b'0')
    }
    fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<(), A::Error> {
        self.push(b'{')?;
        while map.next_key_seed(&mut *self)?.is_some() {
            map.next_value_seed(&mut *self)?;
        }
        self.push(b'}')
    }
    fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<(), A::Error> {
        self.push(b'[')?;
        while seq.next_element_seed(&mut *self)?.is_some() {}
        self.push(b']')
    }
}

fn process(input: &[u8], output: &mut [u8], op: u32) -> Option<usize> {
    let window_bits = if op >= 8 { 15 } else { -15 };
    match op & 7 {
        0 => {
            let (s, n, m) = dec::decompress(
                &mut dec::DecompressorOxide::default(),
                input,
                output,
                0,
                dec::inflate_flags::TINFL_FLAG_USING_NON_WRAPPING_OUTPUT_BUF
                    | if op >= 8 {
                        dec::inflate_flags::TINFL_FLAG_PARSE_ZLIB_HEADER
                    } else {
                        0
                    },
            );
            (s == TINFLStatus::Done && n == input.len()).then_some(m)
        }
        1 => {
            let mut state = enc::CompressorOxide::new(enc::create_comp_flags_from_zip_params(
                1,
                window_bits,
                0,
            ));
            let (s, n, m) = enc::compress(&mut state, input, output, enc::TDEFLFlush::Finish);
            (s == enc::TDEFLStatus::Done && n == input.len()).then_some(m)
        }
        2 => {
            let (buf, s) =
                zlib_rs::decompress_slice(output, input, zlib_rs::InflateConfig { window_bits });
            (s == zlib_rs::ReturnCode::Ok).then_some(buf.len())
        }
        3 => {
            let (buf, s) = zlib_rs::compress_slice(
                output,
                input,
                zlib_rs::DeflateConfig {
                    level: 1,
                    window_bits,
                    ..Default::default()
                },
            );
            (s == zlib_rs::ReturnCode::Ok).then_some(buf.len())
        }
        4 => {
            let mut tape = Tape {
                bytes: output,
                len: 0,
            };
            let mut decoder = serde_json::Deserializer::from_slice(input);
            tape.deserialize(&mut decoder).ok()?;
            decoder.end().ok()?;
            Some(tape.len)
        }
        5 => counts(input, output),
        _ => None,
    }
}

/// # Safety
/// The caller supplies disjoint initialized buffers valid for n and limit bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn peer(x: *const u8, y: *mut u8, n: u32, limit: u32, op: u32) -> u32 {
    let input = unsafe { slice::from_raw_parts(x, n as usize) };
    let output = unsafe { slice::from_raw_parts_mut(y, limit as usize) };
    process(input, output, op).map_or(u32::MAX, |size| size as u32)
}

fn insert(slots: &mut [u64], size: usize, key: u32, add: u32) -> u32 {
    let mut index = key.wrapping_mul(2654435761) as usize & (size - 1);
    loop {
        let slot = &mut slots[size + index];
        if *slot == 0 || (*slot >> 32) as u32 == key {
            let count = (*slot as u32) + add;
            *slot = (u64::from(key) << 32) | u64::from(count);
            return count;
        }
        index = (index + 1) & (size - 1);
    }
}

fn counts(x: &[u8], y: &mut [u8]) -> Option<usize> {
    if x.len() > y.len() || !x.len().is_multiple_of(4) {
        return None;
    }
    let mut slots = [0u64; 262144];
    let mut size = 1024;
    let mut used = 0;
    for (src, dst) in x.as_chunks::<4>().0.iter().zip(y.as_chunks_mut::<4>().0) {
        let key = u32::from_le_bytes(*src);
        let count = insert(&mut slots, size, key, 1);
        if count == 1 {
            used += 1;
            if used > 65536 {
                return None;
            }
            if used == size / 2 && size < 131072 {
                for j in size..2 * size {
                    let old = slots[j];
                    if old != 0 {
                        insert(&mut slots, 2 * size, (old >> 32) as u32, old as u32);
                    }
                }
                size *= 2;
            }
        }
        dst.copy_from_slice(&count.to_le_bytes());
    }
    Some(x.len())
}
