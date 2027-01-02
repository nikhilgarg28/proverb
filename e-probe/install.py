from pathlib import Path
p=Path("compiler/crates/types/src/typed_out.rs")
s=p.read_text()
call=Path('e-probe/compiler_repeat').read_text().replace('return Ok(t::ExprKind::Call','t::ExprKind::Call').replace('});\n                }','}\n                } else {\n                    t::ExprKind::Repeat { value, len, fresh }\n                }')
s=s.replace('                t::ExprKind::Repeat { value, len, fresh }\n',call)
p.write_text(s)
