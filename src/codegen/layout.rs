//! How values are laid out in memory.
//!
//! Fields are ordered by name, so types with the same fields have the same layout, whatever they
//! are called.

use crate::checker::infer::Infer;
use crate::checker::types::*;
use std::collections::{BTreeMap, HashMap};
use std::rc::Rc;

#[derive(Debug)]
pub struct Layout {
    pub size: u64,
    pub align: u64,
    pub kind: Kind,
    /// Some part of it counts its owners.
    pub counted: bool,
}

#[derive(Debug)]
pub enum Kind {
    /// Fits in a register, as this LLVM type.
    Scalar(&'static str),
    /// A pointer to the contents on the heap, for types that contain themselves.
    Boxed,
    /// A pointer to a function with the values that it captured.
    Func,
    /// A pointer to something that the runtime takes care of: a `Task`, or an end of a channel.
    Handle,
    /// A pointer to the elements on the heap, which have this type.
    Vec(Ty),
    /// So many elements of this type, one after the other.
    Array(Ty, u64),
    Tuple(Vec<(u64, Ty)>),
    /// Offset and type by name.
    Record(BTreeMap<String, (u64, Ty)>),
    Enum {
        tag: &'static str,
        /// The tag of each variant. For an `A | B` it depends on the name of the type, and values always
        /// start at the same offset. So an `A | B | C` that is an `A` can be read as an `A | B`.
        numbers: Vec<i64>,
        /// The values of each variant.
        variants: Vec<Vec<(u64, Ty)>>,
    },
}

impl Layout {
    pub fn scalar(&self) -> Option<&'static str> {
        match self.kind {
            Kind::Scalar(ty) => Some(ty),
            Kind::Boxed | Kind::Func | Kind::Handle | Kind::Vec(_) => Some("ptr"),
            _ => None,
        }
    }
}

/// The size of the tag of an `A | B`, which is also the largest alignment of a value.
pub const UNION_TAG: u64 = 8;

/// There is a size that has no value yet. Only while those are computed.
pub const NOT_KNOWN: &str = "a size is not known yet";

/// In bytes.
const LARGEST_ARRAY: u64 = 1 << 20;

/// Remembers the layouts of types without type parameters.
pub struct Layouts<'a> {
    program: &'a super::Program<'a>,
    env: &'a Env,
    known: HashMap<Ty, Result<Rc<Layout>, String>>,
    /// What boxes hold.
    contents: HashMap<Ty, Result<Rc<Layout>, String>>,
}

/// Collects fields one after the other.
struct Packer {
    size: u64,
    align: u64,
    counted: bool,
}

impl Packer {
    fn new(size: u64) -> Self {
        Packer { size, align: size.max(1), counted: false }
    }

    fn add(&mut self, layout: &Layout) -> u64 {
        let offset = self.size.next_multiple_of(layout.align);
        self.size = offset + layout.size;
        self.align = self.align.max(layout.align);
        self.counted |= layout.counted;
        offset
    }

    fn finish(self, kind: Kind) -> Layout {
        Layout {
            size: self.size.next_multiple_of(self.align),
            align: self.align,
            kind,
            counted: self.counted,
        }
    }
}

impl<'a> Layouts<'a> {
    pub fn new(program: &'a super::Program<'a>) -> Self {
        Layouts { program, env: program.env, known: HashMap::new(), contents: HashMap::new() }
    }

    /// `Err` says why values of the type cannot be compiled.
    pub fn of(&mut self, ty: &Ty) -> Result<Rc<Layout>, String> {
        if let Some(known) = self.known.get(ty) {
            return known.clone();
        }
        let ty = &ty.erased();
        let layout = match self.plainest(ty) {
            Ty::Named(id, _) if self.env.is_recursive(id) => {
                Ok(Rc::new(Layout { size: 8, align: 8, kind: Kind::Boxed, counted: true }))
            }
            plain => self.compute(&plain).map(Rc::new),
        };
        self.known.insert(ty.clone(), layout.clone());
        layout
    }

    /// The layout of a value itself, when `of` would say that it is in a box.
    pub fn contents(&mut self, ty: &Ty) -> Result<Rc<Layout>, String> {
        if let Some(known) = self.contents.get(ty) {
            return known.clone();
        }
        let plain = self.plainest(&ty.erased());
        let layout = self.compute(&plain).map(Rc::new);
        self.contents.insert(ty.clone(), layout.clone());
        layout
    }

    /// `Tree & {size: i32}` is a `Tree` if trees have that field, and must have the same layout.
    fn plainest(&self, ty: &Ty) -> Ty {
        let Ty::Meet(meet) = ty else { return ty.clone() };
        let infer = || Infer::new(self.env, &[]);
        let named = meet.named.iter().map(|(id, args)| Ty::Named(*id, args.clone()));
        named.into_iter().find(|named| infer().unify(named, ty)).unwrap_or_else(|| ty.clone())
    }

    fn compute(&mut self, ty: &Ty) -> Result<Layout, String> {
        let scalar =
            |size, ty| Ok(Layout { size, align: size, kind: Kind::Scalar(ty), counted: false });
        let mut packer = Packer::new(0);
        match ty {
            Ty::Prim(prim) => match prim {
                Prim::Bool => scalar(1, "i1"),
                Prim::Char => scalar(4, "i32"),
                Prim::String => {
                    Ok(Layout { size: 8, align: 8, kind: Kind::Scalar("ptr"), counted: true })
                }
                Prim::Int(8, _) => scalar(1, "i8"),
                Prim::Int(16, _) => scalar(2, "i16"),
                Prim::Int(32, _) => scalar(4, "i32"),
                Prim::Int(..) => scalar(8, "i64"),
                Prim::Float(32) => scalar(4, "float"),
                Prim::Float(_) => scalar(8, "double"),
            },
            Ty::Func(..) => Ok(Layout { size: 8, align: 8, kind: Kind::Func, counted: true }),
            // What it has captured.
            Ty::Own(own) => {
                let items: Vec<Ty> = self.program.captured(own).ok_or(NOT_KNOWN)?;
                let items = self.pack(&mut packer, &items)?;
                Ok(packer.finish(Kind::Tuple(items)))
            }
            Ty::Tuple(items) => {
                let items = self.pack(&mut packer, items)?;
                Ok(packer.finish(Kind::Tuple(items)))
            }
            Ty::Union(types) => {
                let (mut variants, mut numbers): (Vec<Vec<(u64, Ty)>>, Vec<i64>) = Default::default();
                let mut largest = Packer::new(UNION_TAG);
                for ty in types {
                    let mut packer = Packer::new(UNION_TAG);
                    let offset = packer.add(&*self.of(ty)?);
                    debug_assert_eq!(offset, UNION_TAG);
                    largest.size = largest.size.max(packer.size);
                    largest.counted |= packer.counted;
                    variants.push(vec![(offset, ty.clone())]);
                    let number = self.number(ty);
                    if numbers.contains(&number) {
                        return Err(format!("two types in `{}` got the same number. Rename one", self.env.show(&Ty::Union(types.clone()))));
                    }
                    numbers.push(number);
                }
                Ok(largest.finish(Kind::Enum { tag: "i64", numbers, variants }))
            }
            // The state of a generator: where it goes on, and its variables.
            Ty::Hidden(HiddenId { of: Giver::Func(id), .. }, args) => {
                let slots = self.program.slots(*id, args).ok_or(NOT_KNOWN)?;
                let items: Vec<Ty> = std::iter::once(Ty::Prim(Prim::Int(32, true))).chain(slots).collect();
                let items = self.pack(&mut packer, &items)?;
                Ok(packer.finish(Kind::Tuple(items)))
            }
            Ty::Hidden(..) => Err(NOT_KNOWN.to_string()),
            Ty::Dyn(_) => Ok(Layout { size: 8, align: 8, kind: Kind::Handle, counted: true }),
            Ty::Named(..) | Ty::Meet(_) => {
                let infer = Infer::new(self.env, &[]);
                if let Some(element) = infer.as_vec(ty) {
                    let kind = Kind::Vec(element.erased());
                    return Ok(Layout { size: 8, align: 8, kind, counted: true });
                }
                if infer.is_handle(ty) {
                    return Ok(Layout { size: 8, align: 8, kind: Kind::Handle, counted: true });
                }
                if let Some((element, size)) = infer.as_array(ty) {
                    let Ty::Size(count) = size else { return Err(NOT_KNOWN.to_string()) };
                    let element = element.erased();
                    let layout = self.of(&element)?;
                    // Variables are on the stack, which is not very large.
                    let size = layout.size.saturating_mul(count);
                    if size > LARGEST_ARRAY {
                        return Err(format!(
                            "`{}` needs {} bytes, but an `Array` can have at most {}. Use a `Vec`",
                            self.env.show(ty),
                            size,
                            LARGEST_ARRAY
                        ));
                    }
                    let (align, counted) = (layout.align, layout.counted && count > 0);
                    return Ok(Layout { size, align, kind: Kind::Array(element, count), counted });
                }
                if let Some((id, args)) = infer.as_enum(ty) {
                    let variants = self.env.variants(id).unwrap_or_default();
                    let (tag, tag_size) = if variants.len() <= 256 { ("i8", 1) } else { ("i32", 4) };
                    let mut layouts = Vec::new();
                    let mut largest = Packer::new(tag_size);
                    for variant in variants {
                        let values: Vec<_> = variant.values.iter().map(|ty| ty.subst(&args).erased()).collect();
                        let mut packer = Packer::new(tag_size);
                        layouts.push(self.pack(&mut packer, &values)?);
                        largest.size = largest.size.max(packer.size);
                        largest.align = largest.align.max(packer.align);
                        largest.counted |= packer.counted;
                    }
                    let numbers = (0..layouts.len() as i64).collect();
                    return Ok(largest.finish(Kind::Enum { tag, numbers, variants: layouts }));
                }
                let facts = infer.facts(ty);
                if !facts.fields.is_empty() || ty.is_empty_record() {
                    let mut fields = BTreeMap::new();
                    for (name, ty) in facts.fields {
                        let ty = ty.erased();
                        let offset = packer.add(&*self.of(&ty)?);
                        fields.insert(name, (offset, ty));
                    }
                    return Ok(packer.finish(Kind::Record(fields)));
                }
                match facts.base {
                    Some(base) => {
                        let base = base.erased();
                        let layout = self.of(&base)?;
                        let kind = match &layout.kind {
                            Kind::Scalar(ty) => Kind::Scalar(ty),
                            Kind::Func => Kind::Func,
                            Kind::Tuple(items) => Kind::Tuple(items.clone()),
                            other => unreachable!("{:?} is not a base", other),
                        };
                        Ok(Layout {
                            size: layout.size,
                            align: layout.align,
                            kind,
                            counted: layout.counted,
                        })
                    }
                    None => Err(format!("`{}` is declared, but not defined", self.env.show(ty))),
                }
            }
            Ty::Error => Err(NOT_KNOWN.to_string()),
            Ty::Held(..) | Ty::Size(_) | Ty::Sum(..) | Ty::Param(_) | Ty::Meta(_) | Ty::Never => {
                unreachable!("{:?} has no layout", ty)
            }
        }
    }

    /// Tells a type in an `A | B` apart, in the same way in all modules (FNV-1a).
    fn number(&self, ty: &Ty) -> i64 {
        let name = self.env.symbol(ty);
        let step = |hash: u64, byte: u8| (hash ^ byte as u64).wrapping_mul(0x100_0000_01b3);
        name.bytes().fold(0xcbf2_9ce4_8422_2325, step) as i64
    }

    fn pack(&mut self, packer: &mut Packer, types: &[Ty]) -> Result<Vec<(u64, Ty)>, String> {
        types.iter().map(|ty| Ok((packer.add(&*self.of(ty)?), ty.clone()))).collect()
    }
}
