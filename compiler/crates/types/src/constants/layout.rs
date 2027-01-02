//! `size_of<T>()` and `align_of<T>()` in constants (`const.eval.supplied`):
//! the layout of a type, read from the declarations that it leads to.

mod spare;

use std::rc::Rc;

use proverb_resolve::{FileId, ItemId, ItemKind};
use proverb_syntax::{Kind as K, Node};
use proverb_target::layout::{Layout, Rule};

use super::{ConstValue, Eval, Length, NoValue, PARTS, R, Shape, Spot, Want};
use crate::items::{Reader, declared_class, last_args};
use crate::ty::IntTy;

/// How deep the parts of a type may nest, together with those of the types
/// that its array lengths measure.
const DEPTH: u32 = 64;

/// What a call asks of the type it names.
#[derive(Clone, Copy)]
pub(crate) enum Query {
    Size,
    Align,
}

impl Query {
    /// The function that asks it.
    pub(crate) fn name(self) -> &'static str {
        match self {
            Query::Size => "size_of",
            Query::Align => "align_of",
        }
    }
}

/// What the call `e` asks if it is one of `size_of` or `align_of`, and the
/// type arguments that it writes.
pub(crate) fn size_call<'r>(
    reader: &Reader<'r>,
    file: FileId,
    e: Node<'r>,
) -> Option<(Query, Vec<Node<'r>>)> {
    if e.kind() != K::CallExpr {
        return None;
    }
    let callee = e.children().find(|c| c.kind() == K::PathExpr)?;
    let proverb_resolve::Def::Item(id) = reader.def(file, super::name_of(callee)?.index())? else {
        return None;
    };
    let is = |item| reader.std().lang_item(item) == Some(id);
    let query = match (is("mem.size_of"), is("mem.align_of")) {
        (true, _) => Query::Size,
        (_, true) => Query::Align,
        _ => return None,
    };
    let types = last_args(callee)
        .into_iter()
        .flat_map(|args| args.children());
    Some((query, types.filter(|c| !c.is_token()).collect()))
}

/// What the call `e` asks if it is `size_of<T>()` or `align_of<T>()`, and
/// `T`.
pub(crate) fn query<'r>(
    reader: &Reader<'r>,
    file: FileId,
    e: Node<'r>,
) -> Option<(Query, Node<'r>)> {
    let (query, types) = size_call(reader, file, e)?;
    let given = e.child(K::Args)?.children().any(|c| !c.is_token());
    match types[..] {
        [ty] if !given => Some((query, ty)),
        _ => None,
    }
}

/// The types whose size or alignment the expression `e` asks for.
pub(crate) fn measured<'r>(reader: &Reader<'r>, file: FileId, e: Node<'r>) -> Vec<Node<'r>> {
    let mut found = vec![];
    let mut todo = vec![e];
    while let Some(e) = todo.pop() {
        match query(reader, file, e) {
            Some((_, ty)) => found.push(ty),
            None => todo.extend(e.children().filter(|c| !c.is_token())),
        }
    }
    found
}

impl<'r> Eval<'_, 'r> {
    pub(super) fn measure(&mut self, query: Query, ty: &Want<'r>) -> R<ConstValue> {
        let layout = self.layout(ty)?;
        let bytes = match query {
            Query::Size => layout.size(),
            Query::Align => layout.align(),
        };
        let bytes = i128::try_from(bytes).map_err(|_| NoValue::Unsupported)?;
        Ok(ConstValue::Int(bytes))
    }

    /// How a value of the type `ty` is laid out.
    fn layout(&mut self, ty: &Want<'r>) -> R<Layout> {
        self.parts += 1;
        if self.parts > PARTS || self.depth == DEPTH {
            return Err(NoValue::Unsupported);
        }
        self.depth += 1;
        let layout = self.shape_layout(self.shape(ty));
        self.depth -= 1;
        layout
    }

    fn shape_layout(&mut self, shape: Shape<'r>) -> R<Layout> {
        let rule = self.rule();
        Ok(match shape {
            Shape::Empty => Layout::ZERO,
            Shape::Never => Layout::NEVER,
            Shape::Int(IntTy::Usize | IntTy::Isize) => rule.word(),
            Shape::Int(int) => rule.int(int.bits(self.cx.target)),
            Shape::Named("bool") => rule.bool(),
            Shape::Named("char") => rule.char(),
            Shape::Named("f32") => rule.float(32),
            Shape::Named("f64") => rule.float(64),
            Shape::Pointer | Shape::Function => rule.pointer(),
            Shape::Static(target) => match self.shape(&target) {
                Shape::Slice(_) | Shape::Named("str") => rule.slice(),
                Shape::Other => return Err(NoValue::Unsupported),
                _ => rule.pointer(),
            },
            Shape::Array(elem, len) => {
                let elem = self.layout(&elem)?;
                let len = self.length(len)?;
                let layout = rule.array(elem, len);
                fits(elem.count > 0 && len > 0, layout)?
            }
            Shape::Tuple(parts) => self.product(&parts)?,
            Shape::Data(id, args) => self.data(id, &args)?,
            Shape::Slice(_) | Shape::Named(_) | Shape::Other => {
                return Err(NoValue::Unsupported);
            }
        })
    }

    fn rule(&self) -> Rule {
        Rule {
            pointer_bits: self.cx.target.pointer_width.bits(),
            scalars: self.cx.target.scalar_align,
        }
    }

    /// A tuple, or a variant without a fixed layout, of these fields.
    fn product(&mut self, fields: &[Want<'r>]) -> R<Layout> {
        let fields = self.fitting(fields)?;
        Ok(self.rule().product(&fields, None))
    }

    /// The layouts of these fields, which are in range together.
    fn fitting(&mut self, fields: &[Want<'r>]) -> R<Vec<Layout>> {
        let fields = (fields.iter())
            .map(|ty| self.layout(ty))
            .collect::<R<Vec<_>>>()?;
        let bytes = fields.iter().any(|l| l.count > 0);
        fits(bytes, self.rule().product(&fields, None))?;
        Ok(fields)
    }

    /// The layout of the struct, enum or union `id` at these arguments.
    fn data(&mut self, id: ItemId, args: &Rc<[Want<'r>]>) -> R<Layout> {
        // with arguments, one type may hold another of the same declaration
        if !args.is_empty() {
            return self.declared_layout(id, args);
        }
        if let Some(layout) = self.layouts.get(&id) {
            return Ok(*layout);
        }
        let spot = Spot::Size(id);
        if let Some(first) = self.active.iter().position(|&s| s == spot) {
            // a type that holds itself is refused where it is declared
            // (`types.decl.finite`)
            return Err(match first < self.inline {
                true => NoValue::Circle(self.active[first..].to_vec()),
                false => NoValue::Unsupported,
            });
        }
        self.active.push(spot);
        let layout = self.declared_layout(id, args);
        self.active.pop();
        let layout = layout?;
        self.layouts.insert(id, layout);
        Ok(layout)
    }

    fn declared_layout(&mut self, id: ItemId, args: &Rc<[Want<'r>]>) -> R<Layout> {
        let class = declared_class(self.reader, id);
        if class.logical {
            return Ok(Layout::ZERO);
        }
        let kind = self.reader.item(id).kind;
        if kind == ItemKind::Struct {
            let mut fields = self.fitting(&self.fields(id, args))?;
            self.bounded(id, args, &mut fields)?;
            let align = match self.declared_align(id, args) {
                None => None,
                Some(align) => Some(self.length(align)?),
            };
            let mut layout = match self.fixed(id) {
                true => self.rule().fixed(&fields, align),
                false => self.rule().product(&fields, align),
            };
            // what lies in a cell gives no spare values (`cell.bytes`)
            if self.reader.unrecorded().world.lang_item("cell.content") == Some(id) {
                layout = layout.bare();
            }
            return fits(fields.iter().any(|l| l.count > 0), layout);
        }
        let variants = self.variants(id, args);
        let union = kind == ItemKind::Union;
        // a Phantom enum has no tag (`erase.phantom`)
        if class.phantom && !union && self.phantom(&Want::Data(id, args.clone()), DEPTH) {
            return Ok(Layout::ZERO);
        }
        let rule = self.rule();
        let declared = self.declared_tag(id).filter(|_| !union);
        if !union && declared.is_none() {
            let variants = (variants.iter())
                .map(|payload| self.fitting(payload))
                .collect::<R<Vec<_>>>()?;
            let layout = rule.r#enum(&variants).layout;
            let bytes = layout.count > 0 || variants.iter().flatten().any(|l| l.count > 0);
            return fits(bytes, layout);
        }
        let variants = (variants.into_iter())
            .map(|payload| match declared.is_some() || self.fixed(id) {
                true => {
                    let fields = self.fitting(&payload)?;
                    let bytes = fields.iter().any(|l| l.count > 0);
                    fits(bytes, self.rule().fixed(&fields, None))
                }
                false => self.product(&payload),
            })
            .collect::<R<Vec<_>>>()?;
        let bytes = variants.iter().any(|l| l.count > 0);
        let payloads = fits(bytes, rule.union(&variants))?;
        // a struct of C: the tag, then the union of the payloads
        // (`layout.repr.tag`)
        match declared {
            Some(tag) => {
                let tag = rule.int(tag.bits(self.cx.target));
                fits(true, rule.fixed(&[tag, payloads], None))
            }
            None => Ok(payloads),
        }
    }

    /// Whether the fields lie in the order in which they are declared
    /// (`layout.repr`).
    fn fixed(&self, id: ItemId) -> bool {
        let item = self.reader.item(id);
        let own = self.reader.node(item.file, item.node);
        // an open struct of a spec has it there
        let (file, node) = self.reader.unrecorded().world.attributed(id);
        let text = self.reader.text(file);
        own.child(K::Extern).is_some()
            || crate::objects::imported(own)
            || proverb_syntax::fixed_repr(self.reader.node(file, node), text).is_some()
    }

    /// The type of the tag that an enum is declared with.
    fn declared_tag(&self, id: ItemId) -> Option<IntTy> {
        // an open enum of a spec has it there
        let (file, node) = self.reader.unrecorded().world.attributed(id);
        let text = self.reader.text(file);
        let (tag, _) = proverb_syntax::declared_tag(self.reader.node(file, node), text)?;
        IntTy::from_name(tag.text(text))
    }

    /// Whether a value of the type `ty` does not exist when the program runs
    /// (`types.class.phantom`).
    fn phantom(&self, ty: &Want<'r>, depth: u32) -> bool {
        let Some(depth) = depth.checked_sub(1) else {
            return false;
        };
        let all = |parts: Vec<Want<'r>>| parts.iter().all(|p| self.phantom(p, depth));
        match self.shape(ty) {
            Shape::Empty | Shape::Never => true,
            Shape::Tuple(parts) => all(parts),
            Shape::Array(elem, _) => self.phantom(&elem, depth),
            Shape::Data(id, args) => {
                let class = declared_class(self.reader, id);
                class.logical
                    || class.phantom
                        && match self.reader.item(id).kind {
                            ItemKind::Struct => all(self.fields(id, &args)),
                            ItemKind::Enum => {
                                let mut variants = self.variants(id, &args);
                                variants.len() <= 1 && variants.pop().is_none_or(all)
                            }
                            _ => false,
                        }
            }
            _ => false,
        }
    }

    /// The types of a struct's fields, in the order they are declared in.
    fn fields(&self, id: ItemId, args: &Rc<[Want<'r>]>) -> Vec<Want<'r>> {
        let item = self.reader.item(id);
        let decl = self.reader.node(item.file, item.node);
        let lists =
            (decl.children()).filter(|c| matches!(c.kind(), K::FieldList | K::TupleFieldList));
        lists
            .flat_map(|list| list.children())
            .filter(|c| matches!(c.kind(), K::Field | K::TupleField))
            .map(|field| {
                self.part_ty(id, args, |_| {
                    field.children().find(|c| c.kind().is_type_node())
                })
            })
            .collect()
    }

    /// The types in each variant of an enum or union.
    fn variants(&self, id: ItemId, args: &Rc<[Want<'r>]>) -> Vec<Vec<Want<'r>>> {
        let item = self.reader.item(id);
        let decl = self.reader.node(item.file, item.node);
        let list = decl.child(K::VariantList);
        list.into_iter()
            .flat_map(|list| list.children())
            .filter(|c| c.kind() == K::Variant)
            .map(|variant| {
                let payload = variant.child(K::TupleType).into_iter();
                (payload.flat_map(|payload| payload.children()))
                    .filter(|c| !c.is_token())
                    .map(|c| self.part_ty(id, args, |_| super::component(c)))
                    .collect()
            })
            .collect()
    }

    /// The alignment that a struct is declared with (`layout.repr.align`).
    fn declared_align(&self, id: ItemId, args: &Rc<[Want<'r>]>) -> Option<Length<'r>> {
        // an open struct of a spec has it there
        let (file, node) = self.reader.unrecorded().world.attributed(id);
        let decl = self.reader.node(file, node);
        let align = proverb_syntax::declared_align(decl)?;
        let scope = super::Scope {
            params: decl.child(K::Generics),
            args: args.clone(),
            ..super::Scope::default()
        };
        Some(Length::Written(file, align, scope))
    }
}

/// `layout` of a type that has bytes if `bytes`: the rule gives an empty one
/// where it would be over the largest size.
fn fits(bytes: bool, layout: Layout) -> R<Layout> {
    match bytes && layout.count == 0 {
        true => Err(NoValue::Unsupported),
        false => Ok(layout),
    }
}
