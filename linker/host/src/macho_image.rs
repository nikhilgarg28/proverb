//! A thin macOS arm64 executable for a self-contained text contribution.
use super::Result;
use object::{
    LittleEndian, Object, ObjectSection, ObjectSymbol, macho as m, read::macho::MachOFile64,
    write::macho as w,
};
use sha2::{Digest, Sha256};

const BASE: u64 = 1 << 32;
const PAGE: usize = 16 << 10;
const TEXT_OFFSET: usize = 1024;
const SIGN_PAGE: usize = 4096;
const SIGN_IDENTIFIER: &[u8; 8] = b"proverb\0";

pub fn link(inputs: &[Vec<u8>], entry: &str) -> Result<Vec<u8>> {
    let [input] = inputs else {
        return Err("expected one self-contained Mach-O object".into());
    };
    let file = MachOFile64::<LittleEndian>::parse(input.as_slice())?;
    if file.architecture() != object::Architecture::Aarch64
        || file.kind() != object::ObjectKind::Relocatable
        || file.macho_header().cpusubtype.get(LittleEndian) != m::CPU_SUBTYPE_ARM64_ALL.into()
    {
        return Err("expected an ordinary ARM64 Mach-O object".into());
    }
    let mut commands = file.macho_load_commands()?;
    while let Some(command) = commands.next()? {
        match command.cmd() {
            m::LC_SEGMENT_64 | m::LC_SYMTAB | m::LC_DYSYMTAB => (),
            m::LC_BUILD_VERSION => {
                let version: &m::BuildVersionCommand<LittleEndian> = command.data()?;
                if version.platform.get(LittleEndian) != m::PLATFORM_MACOS
                    || version.minos.get(LittleEndian).0 > 0xb0000
                {
                    return Err("unsupported Mach-O build platform or minimum OS".into());
                }
            }
            _ => return Err("unsupported Mach-O object load command".into()),
        }
    }
    let mut sections = file.sections();
    let text = sections.next().ok_or("missing text section")?;
    if sections.next().is_some()
        || text.name()? != "__text"
        || text.segment_name()? != Some("__TEXT")
        || !text.macho_relocations()?.is_empty()
        || !text.align().is_power_of_two()
        || text.align() > 16
        || text.size() == 0
        || text.size() > 256 << 20
        || text.size() % 4 != 0
    {
        return Err("expected one relocation-free ARM64 text section".into());
    }
    let object::SectionFlags::MachO {
        flags,
        reserved2: 0,
    } = text.flags()
    else {
        return Err("expected Mach-O section flags".into());
    };
    if flags.0 & !(m::S_ATTR_PURE_INSTRUCTIONS | m::S_ATTR_SOME_INSTRUCTIONS).0 != 0
        || text.data()?.len() as u64 != text.size()
    {
        return Err("unsupported Mach-O text attributes or extent".into());
    }
    let mut start = None;
    for symbol in file.symbols() {
        if symbol.is_undefined() || symbol.is_weak() || symbol.section_index() != Some(text.index())
        {
            return Err("unsupported Mach-O symbol".into());
        }
        if symbol.name()? == entry && symbol.is_global() {
            let value = symbol
                .address()
                .checked_sub(text.address())
                .ok_or("invalid entry")?;
            if value >= text.size() || value % 4 != 0 || start.replace(value).is_some() {
                return Err("invalid or duplicate entry".into());
            }
        }
    }
    executable(text.data()?, start.ok_or("missing Mach-O entry symbol")?)
}

fn name(bytes: &[u8]) -> [u8; 16] {
    let mut field = [0; 16];
    field[..bytes.len()].copy_from_slice(bytes);
    field
}

fn executable(code: &[u8], entry: u64) -> Result<Vec<u8>> {
    let signed_len = (TEXT_OFFSET + code.len()).next_multiple_of(PAGE);
    let pages = signed_len.div_ceil(SIGN_PAGE);
    let directory_len = 88 + SIGN_IDENTIFIER.len() + pages * 32;
    let signature_len = 24 + directory_len;
    let enc = w::Encoder::new(LittleEndian, true);
    let mut commands = Vec::new();
    let rx = m::VM_PROT_READ | m::VM_PROT_EXECUTE;
    let segment = |cmds: &mut Vec<u8>, segment, vmaddr, vmsize, fileoff, filesize, prot, nsects| {
        enc.segment_command(
            cmds,
            &w::SegmentCommand {
                segname: name(segment),
                vmaddr,
                vmsize,
                fileoff,
                filesize,
                maxprot: prot,
                initprot: prot,
                nsects,
                flags: m::SegmentFlags(0),
            },
        );
    };
    segment(&mut commands, b"__PAGEZERO", 0, BASE, 0, 0, m::VmProt(0), 0);
    segment(
        &mut commands,
        b"__TEXT",
        BASE,
        signed_len as u64,
        0,
        signed_len as u64,
        rx,
        1,
    );
    enc.section_header(
        &mut commands,
        &w::SectionHeader {
            sectname: name(b"__text"),
            segname: name(b"__TEXT"),
            addr: BASE + TEXT_OFFSET as u64,
            size: code.len() as u64,
            offset: TEXT_OFFSET as u32,
            align: 4,
            reloff: 0,
            nreloc: 0,
            flags: m::S_ATTR_PURE_INSTRUCTIONS | m::S_ATTR_SOME_INSTRUCTIONS,
            reserved1: 0,
            reserved2: 0,
            reserved3: 0,
        },
    );
    segment(
        &mut commands,
        b"__LINKEDIT",
        BASE + signed_len as u64,
        signature_len.next_multiple_of(PAGE) as u64,
        signed_len as u64,
        signature_len as u64,
        m::VM_PROT_READ,
        0,
    );
    enc.dyld_info_command(
        &mut commands,
        m::LC_DYLD_INFO_ONLY,
        &w::DyldInfoCommand {
            rebase_off: 0,
            rebase_size: 0,
            bind_off: 0,
            bind_size: 0,
            weak_bind_off: 0,
            weak_bind_size: 0,
            lazy_bind_off: 0,
            lazy_bind_size: 0,
            export_off: 0,
            export_size: 0,
        },
    );
    let mut loader = 12u32.to_le_bytes().to_vec();
    loader.extend_from_slice(b"/usr/lib/dyld\0");
    loader.resize(loader.len().next_multiple_of(8), 0);
    enc.load_command(&mut commands, m::LC_LOAD_DYLINKER, &loader);
    let mut identity = blake3::Hasher::new_derive_key("Proverb arm64 executable UUID v1");
    identity.update(&entry.to_le_bytes());
    identity.update(code);
    enc.load_command(
        &mut commands,
        m::LC_UUID,
        &identity.finalize().as_bytes()[..16],
    );
    enc.build_version_command(
        &mut commands,
        &w::BuildVersionCommand {
            platform: m::PLATFORM_MACOS,
            minos: m::Version(0xb0000),
            sdk: m::Version(0xb0000),
            ntools: 0,
        },
    );
    let mut main = [0; 16];
    main[..8].copy_from_slice(&(TEXT_OFFSET as u64 + entry).to_le_bytes());
    enc.load_command(&mut commands, m::LC_MAIN, &main);
    enc.dylib_command(
        &mut commands,
        &w::DylibCommand {
            cmd: m::LC_LOAD_DYLIB,
            name: b"/usr/lib/libSystem.B.dylib",
            timestamp: 0,
            current_version: m::Version(0x10000),
            compatibility_version: m::Version(0x10000),
        },
    );
    enc.linkedit_data_command(
        &mut commands,
        m::LC_CODE_SIGNATURE,
        signed_len as u32,
        signature_len as u32,
    );
    let mut image = Vec::with_capacity(signed_len + signature_len);
    enc.mach_header(
        &mut image,
        &w::MachHeader {
            cputype: m::CPU_TYPE_ARM64,
            cpusubtype: m::CPU_SUBTYPE_ARM64_ALL.into(),
            filetype: m::MH_EXECUTE,
            ncmds: 10,
            sizeofcmds: commands.len() as u32,
            flags: m::MH_NOUNDEFS | m::MH_DYLDLINK | m::MH_TWOLEVEL | m::MH_PIE,
        },
    );
    image.extend(commands);
    if image.len() > TEXT_OFFSET {
        return Err("Mach-O load commands exceed reserved extent".into());
    }
    image.resize(TEXT_OFFSET, 0);
    image.extend_from_slice(code);
    image.resize(signed_len, 0);
    // Embedded signature with one ad hoc CodeDirectory v0x20400.
    for word in [
        m::CSMAGIC_EMBEDDED_SIGNATURE,
        signature_len as u32,
        1,
        0,
        24,
        0,
        m::CSMAGIC_CODEDIRECTORY,
        directory_len as u32,
        0x20400,
        0x20002,
        96,
        88,
        0,
        pages as u32,
        signed_len as u32,
    ] {
        image.extend(word.to_be_bytes());
    }
    image.extend([32, 2, 0, 12]);
    image.extend([0; 32]); // spare, scatter, team, spare3, codeLimit64 and execSegBase
    image.extend((signed_len as u64).to_be_bytes());
    image.extend(1u64.to_be_bytes()); // CS_EXECSEG_MAIN_BINARY
    image.extend(SIGN_IDENTIFIER);
    for i in 0..pages {
        let digest = Sha256::digest(&image[i * SIGN_PAGE..(i + 1) * SIGN_PAGE]);
        image.extend_from_slice(&digest);
    }
    super::macho_pages::verify(&image)?;
    Ok(image)
}
