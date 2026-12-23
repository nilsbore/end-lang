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
}

#[derive(Debug)]
pub enum Kind {
    /// Fits in a register, as this LLVM type.
    Scalar(&'static str),
    Tuple(Vec<(u64, Ty)>),
    /// Offset and type by name.
    Record(BTreeMap<String, (u64, Ty)>),
    Enum {
        tag: &'static str,
        /// The values of each variant.
        variants: Vec<Vec<(u64, Ty)>>,
    },
}

impl Layout {
    pub fn scalar(&self) -> Option<&'static str> {
        match self.kind {
            Kind::Scalar(ty) => Some(ty),
            _ => None,
        }
    }
}

/// Remembers the layouts of types without type parameters.
pub struct Layouts<'a> {
    env: &'a Env,
    known: HashMap<Ty, Result<Rc<Layout>, String>>,
    /// The types being laid out, to notice types that contain themselves.
    current: Vec<Ty>,
}

/// Collects fields one after the other.
struct Packer {
    size: u64,
    align: u64,
}

impl Packer {
    fn add(&mut self, layout: &Layout) -> u64 {
        let offset = self.size.next_multiple_of(layout.align);
        self.size = offset + layout.size;
        self.align = self.align.max(layout.align);
        offset
    }

    fn finish(self, kind: Kind) -> Layout {
        Layout { size: self.size.next_multiple_of(self.align), align: self.align, kind }
    }
}

impl<'a> Layouts<'a> {
    pub fn new(env: &'a Env) -> Self {
        Layouts { env, known: HashMap::new(), current: Vec::new() }
    }

    /// `Err` says why values of the type cannot be compiled.
    pub fn of(&mut self, ty: &Ty) -> Result<Rc<Layout>, String> {
        if let Some(known) = self.known.get(ty) {
            return known.clone();
        }
        if self.current.contains(ty) {
            let ty = self.env.show(ty);
            return Err(format!("`{}` contains itself, which cannot be compiled yet", ty));
        }
        self.current.push(ty.clone());
        let layout = self.compute(ty).map(Rc::new);
        self.current.pop();
        // Inside a type that contains itself, the error is about the outer type.
        if layout.is_ok() || self.current.is_empty() {
            self.known.insert(ty.clone(), layout.clone());
        }
        layout
    }

    fn compute(&mut self, ty: &Ty) -> Result<Layout, String> {
        let scalar = |size, ty| Ok(Layout { size, align: size, kind: Kind::Scalar(ty) });
        let mut packer = Packer { size: 0, align: 1 };
        match ty {
            Ty::Prim(prim) => match prim {
                Prim::Bool => scalar(1, "i1"),
                Prim::Char => scalar(4, "i32"),
                Prim::String => scalar(8, "ptr"),
                Prim::Int(8, _) => scalar(1, "i8"),
                Prim::Int(16, _) => scalar(2, "i16"),
                Prim::Int(32, _) => scalar(4, "i32"),
                Prim::Int(..) => scalar(8, "i64"),
                Prim::Float(32) => scalar(4, "float"),
                Prim::Float(_) => scalar(8, "double"),
            },
            Ty::Func(..) => scalar(8, "ptr"),
            Ty::Tuple(items) => {
                let items = self.pack(&mut packer, items)?;
                Ok(packer.finish(Kind::Tuple(items)))
            }
            Ty::Named(..) | Ty::Meet(_) => {
                let infer = Infer::new(self.env, &[]);
                if let Some((id, args)) = infer.as_enum(ty) {
                    let variants = self.env.variants(id).unwrap_or_default();
                    let (tag, tag_size) = if variants.len() <= 256 { ("i8", 1) } else { ("i32", 4) };
                    let mut layouts = Vec::new();
                    let mut largest = Packer { size: tag_size, align: tag_size };
                    for variant in variants {
                        let values: Vec<_> = variant.values.iter().map(|ty| ty.subst(&args)).collect();
                        let mut packer = Packer { size: tag_size, align: tag_size };
                        layouts.push(self.pack(&mut packer, &values)?);
                        largest.size = largest.size.max(packer.size);
                        largest.align = largest.align.max(packer.align);
                    }
                    return Ok(largest.finish(Kind::Enum { tag, variants: layouts }));
                }
                let facts = infer.facts(ty);
                if !facts.fields.is_empty() {
                    let mut fields = BTreeMap::new();
                    for (name, ty) in facts.fields {
                        let offset = packer.add(&*self.of(&ty)?);
                        fields.insert(name, (offset, ty));
                    }
                    return Ok(packer.finish(Kind::Record(fields)));
                }
                match facts.base {
                    Some(base) => {
                        let layout = self.of(&base)?;
                        let kind = match &layout.kind {
                            Kind::Scalar(ty) => Kind::Scalar(ty),
                            Kind::Tuple(items) => Kind::Tuple(items.clone()),
                            other => unreachable!("{:?} is not a base", other),
                        };
                        Ok(Layout { size: layout.size, align: layout.align, kind })
                    }
                    None => Err(format!("`{}` is declared, but not defined", self.env.show(ty))),
                }
            }
            Ty::Param(_) | Ty::Meta(_) | Ty::Never | Ty::Error => {
                unreachable!("{:?} has no layout", ty)
            }
        }
    }

    fn pack(&mut self, packer: &mut Packer, types: &[Ty]) -> Result<Vec<(u64, Ty)>, String> {
        types.iter().map(|ty| Ok((packer.add(&*self.of(ty)?), ty.clone()))).collect()
    }
}
