use std::collections::HashMap;
use std::error::Error;
use std::fs::{self, File, OpenOptions};
use std::io::{BufRead, BufReader, Read, Seek, SeekFrom, Write};
use std::path::Path;
use std::time::Instant;

use lmdb::{Environment, Transaction, WriteFlags};
use redb::{Database, TableDefinition};
use rusqlite::{Connection, params};

type Result<T> = std::result::Result<T, Box<dyn Error>>;
type Entry = ([u8; 32], Vec<u8>);
const TABLE: TableDefinition<&[u8], &[u8]> = TableDefinition::new("artifacts");

fn trace(path: &str) -> Result<Vec<Entry>> {
    let bytes = fs::read(path)?;
    let mut cursor = bytes.as_slice();
    let mut entries = Vec::new();
    while !cursor.is_empty() {
        let mut key = [0; 32];
        cursor.read_exact(&mut key)?;
        let mut size = [0; 4];
        cursor.read_exact(&mut size)?;
        let len = u32::from_le_bytes(size) as usize;
        let (data, rest) = cursor.split_at_checked(len).ok_or("invalid trace")?;
        entries.push((key, data.to_vec()));
        cursor = rest;
    }
    Ok(entries)
}

fn files(root: &Path, entries: &[Entry]) -> Result<usize> {
    let mut hits = 0;
    for (key, expected) in entries {
        let name = blake3::Hash::from_bytes(*key).to_hex();
        let path = root.join(name.as_str());
        match fs::read(&path) {
            Ok(value) => {
                assert_eq!(&value, expected);
                hits += 1;
            }
            Err(err) if err.kind() == std::io::ErrorKind::NotFound => {
                let tmp = root.join("pending");
                fs::write(&tmp, expected)?;
                fs::rename(tmp, path)?;
            }
            Err(err) => return Err(err.into()),
        }
    }
    Ok(hits)
}

fn packed(root: &Path, entries: &[Entry]) -> Result<usize> {
    let path = root.join("segment");
    let mut writer = OpenOptions::new().append(true).create(true).open(&path)?;
    let mut reader = BufReader::new(File::open(path)?);
    let mut index = HashMap::new();
    let mut end = 0;
    while !reader.fill_buf()?.is_empty() {
        let mut key = [0; 32];
        reader.read_exact(&mut key)?;
        let mut len = [0; 4];
        reader.read_exact(&mut len)?;
        let len = u32::from_le_bytes(len);
        index.insert(key, (end + 36, len));
        reader.seek_relative(i64::from(len))?;
        end += 36 + u64::from(len);
    }
    let mut hits = 0;
    for (key, value) in entries {
        if let Some(&(offset, len)) = index.get(key) {
            reader.seek(SeekFrom::Start(offset))?;
            let mut found = vec![0; len as usize];
            reader.read_exact(&mut found)?;
            assert_eq!(&found, value);
            hits += 1;
        } else {
            let len = u32::try_from(value.len())?;
            writer.write_all(key)?;
            writer.write_all(&len.to_le_bytes())?;
            writer.write_all(value)?;
            index.insert(*key, (end + 36, len));
            end += 36 + u64::from(len);
        }
    }
    Ok(hits)
}

fn sqlite(root: &Path, entries: &[Entry]) -> Result<usize> {
    use rusqlite::OptionalExtension;
    let mut db = Connection::open(root.join("store.db"))?;
    db.execute_batch(
        "PRAGMA journal_mode=WAL; PRAGMA synchronous=NORMAL;
        CREATE TABLE IF NOT EXISTS artifacts(k BLOB PRIMARY KEY, v BLOB NOT NULL) WITHOUT ROWID;",
    )?;
    let txn = db.transaction()?;
    let mut hits = 0;
    {
        let mut read = txn.prepare("SELECT v FROM artifacts WHERE k=?1")?;
        let mut write = txn.prepare("INSERT INTO artifacts VALUES (?1,?2)")?;
        for (key, value) in entries {
            if let Some(found) = read
                .query_row([key], |row| row.get::<_, Vec<u8>>(0))
                .optional()?
            {
                assert_eq!(&found, value);
                hits += 1;
            } else {
                write.execute(params![key, value])?;
            }
        }
    }
    txn.commit()?;
    Ok(hits)
}

fn lmdb(root: &Path, entries: &[Entry]) -> Result<usize> {
    let env = Environment::new().set_map_size(256 << 20).open(root)?;
    let table = env.open_db(None)?;
    let mut txn = env.begin_rw_txn()?;
    let mut hits = 0;
    for (key, value) in entries {
        match txn.get(table, key) {
            Ok(found) => {
                assert_eq!(found, value);
                hits += 1;
            }
            Err(lmdb::Error::NotFound) => txn.put(table, key, value, WriteFlags::empty())?,
            Err(err) => return Err(err.into()),
        }
    }
    txn.commit()?;
    Ok(hits)
}

fn redb(root: &Path, entries: &[Entry]) -> Result<usize> {
    let db = Database::create(root.join("store.redb"))?;
    let txn = db.begin_write()?;
    let mut hits = 0;
    {
        use redb::ReadableTable;
        let mut table = txn.open_table(TABLE)?;
        for (key, value) in entries {
            if let Some(found) = table.get(key.as_slice())? {
                assert_eq!(found.value(), value);
                hits += 1;
                continue;
            }
            table.insert(key.as_slice(), value.as_slice())?;
        }
    }
    txn.commit()?;
    Ok(hits)
}

fn main() -> Result<()> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let [backend, root, snapshot] = args.as_slice() else {
        return Err("expected backend, store directory and trace".into());
    };
    let entries = trace(snapshot)?;
    let root = Path::new(root);
    fs::create_dir_all(root)?;
    let start = Instant::now();
    let hits = match backend.as_str() {
        "files" => files(root, &entries),
        "packed" => packed(root, &entries),
        "lmdb" => lmdb(root, &entries),
        "redb" => redb(root, &entries),
        "sqlite" => sqlite(root, &entries),
        _ => return Err("unknown backend".into()),
    }?;
    println!(
        "{} {} {}",
        entries.len(),
        hits,
        start.elapsed().as_secs_f64() * 1000.0
    );
    Ok(())
}
