use std::collections::HashSet;
use std::fmt;

use bayleaf_syntax::ArrowKind;

/// The type without the constraints of all its parts.
#[must_use]
pub fn deep_base_type(ty: &Ty) -> Ty {
    match ty {
        Ty::Nat => Ty::Int,
        Ty::Subset { base, .. } => deep_base_type(base),
        _ => ty.map_children(&mut deep_base_type),
    }
}

/// Stable definition identifier assigned by [`bayleaf_resolve`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct DefId(pub u32);

/// Stable local/parameter variable identifier within a callable or expression scope.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct LocalId(pub u32);

impl LocalId {
    const FIRST_TRACKER: u32 = 0x4000_0000;

    /// The id of the definite-assignment tracker of this local.
    #[must_use]
    pub const fn tracker(self) -> Self {
        Self(Self::FIRST_TRACKER | self.0)
    }

    #[must_use]
    pub const fn is_tracker(self) -> bool {
        self.0 >= Self::FIRST_TRACKER
    }
}

/// Resolved Dafny type.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Ty {
    Bool,
    Int,
    Nat,
    Real,
    Fp32,
    Fp64,
    Char,
    Seq(Box<Self>),
    Set(Box<Self>),
    ISet(Box<Self>),
    MultiSet(Box<Self>),
    Map(Box<Self>, Box<Self>),
    IMap(Box<Self>, Box<Self>),
    Tuple(Vec<Self>),
    Ghost(Box<Self>),
    Arrow {
        kind: ArrowKind,
        params: Vec<Self>,
        ret: Box<Self>,
    },
    Datatype {
        id: DefId,
        name: String,
        args: Vec<Self>,
    },
    Subset {
        id: DefId,
        name: String,
        base: Box<Self>,
        args: Vec<Self>,
    },
    Newtype {
        id: DefId,
        name: String,
        base: Box<Self>,
    },
    Opaque {
        id: DefId,
        name: String,
        args: Vec<Self>,
    },
    Class {
        id: DefId,
        name: String,
        args: Vec<Self>,
        nullable: bool,
    },
    Trait {
        id: DefId,
        name: String,
        args: Vec<Self>,
        nullable: bool,
    },
    Array {
        dims: usize,
        elem: Box<Self>,
        nullable: bool,
    },
    BitVec(u32),
    Ordinal,
    Field,
    Object {
        nullable: bool,
    },
    TypeParam {
        id: u32,
        name: String,
    },
    Proxy(u32),
    Error,
}

/// The position of an arrow kind in `->`, `-->`, `~>`: each kind includes the ones before it.
pub(crate) const fn arrow_generality(kind: ArrowKind) -> u8 {
    match kind {
        ArrowKind::Pure => 0,
        ArrowKind::Partial => 1,
        ArrowKind::Total => 2,
    }
}

impl Ty {
    #[must_use]
    pub fn string() -> Self {
        Self::Seq(Box::new(Self::Char))
    }

    #[must_use]
    pub fn is_string(&self) -> bool {
        matches!(self, Self::Seq(inner) if matches!(inner.as_ref(), Self::Char))
    }

    #[must_use]
    pub fn unwrap_ghost(&self) -> &Self {
        match self {
            Self::Ghost(inner) => inner.unwrap_ghost(),
            other => other,
        }
    }

    #[must_use]
    pub fn unwrap_subset_base(&self) -> &Self {
        match self {
            Self::Subset { base, .. } => base.unwrap_subset_base(),
            other => other,
        }
    }

    #[must_use]
    pub fn unwrap_newtype_and_subset_base(&self) -> &Self {
        match self {
            Self::Subset { base, .. } | Self::Newtype { base, .. } => {
                base.unwrap_newtype_and_subset_base()
            }
            other => other,
        }
    }

    #[must_use]
    pub fn is_int_family(&self) -> bool {
        matches!(
            self.unwrap_newtype_and_subset_base(),
            Self::Int | Self::Nat | Self::BitVec(_) | Self::Ordinal
        )
    }

    /// Replaces the types that inference did not find by `int`, except those in `keep`.
    pub(crate) fn default_proxies(&self, keep: &HashSet<u32>) -> Self {
        match self {
            Self::Proxy(id) if !keep.contains(id) => Self::Int,
            Self::Proxy(_) => self.clone(),
            _ => self.map_children(&mut |child| child.default_proxies(keep)),
        }
    }

    /// Adds the ids of all types in `self` that are not known yet.
    pub(crate) fn collect_proxy_ids(&self, out: &mut HashSet<u32>) {
        if let Self::Proxy(id) = self {
            out.insert(*id);
        }
        self.for_each_child(&mut |child| child.collect_proxy_ids(out));
    }

    pub fn for_each_child(&self, f: &mut dyn FnMut(&Self)) {
        match self {
            Self::Seq(t)
            | Self::Set(t)
            | Self::ISet(t)
            | Self::MultiSet(t)
            | Self::Ghost(t)
            | Self::Newtype { base: t, .. }
            | Self::Array { elem: t, .. } => f(t),
            Self::Map(k, v) | Self::IMap(k, v) => {
                f(k);
                f(v);
            }
            Self::Arrow { params, ret, .. } => {
                params.iter().for_each(&mut *f);
                f(ret);
            }
            Self::Subset { base, args, .. } => {
                f(base);
                args.iter().for_each(f);
            }
            Self::Tuple(args)
            | Self::Datatype { args, .. }
            | Self::Opaque { args, .. }
            | Self::Class { args, .. }
            | Self::Trait { args, .. } => args.iter().for_each(f),
            _ => {}
        }
    }

    #[must_use]
    pub fn map_children(&self, f: &mut impl FnMut(&Self) -> Self) -> Self {
        match self {
            Self::Seq(t) => Self::Seq(Box::new(f(t))),
            Self::Set(t) => Self::Set(Box::new(f(t))),
            Self::ISet(t) => Self::ISet(Box::new(f(t))),
            Self::MultiSet(t) => Self::MultiSet(Box::new(f(t))),
            Self::Map(k, v) => Self::Map(Box::new(f(k)), Box::new(f(v))),
            Self::IMap(k, v) => Self::IMap(Box::new(f(k)), Box::new(f(v))),
            Self::Tuple(elems) => Self::Tuple(elems.iter().map(f).collect()),
            Self::Ghost(t) => Self::Ghost(Box::new(f(t))),
            Self::Arrow { kind, params, ret } => Self::Arrow {
                kind: *kind,
                params: params.iter().map(&mut *f).collect(),
                ret: Box::new(f(ret)),
            },
            Self::Datatype { id, name, args } => Self::Datatype {
                id: *id,
                name: name.clone(),
                args: args.iter().map(f).collect(),
            },
            Self::Subset {
                id,
                name,
                base,
                args,
            } => Self::Subset {
                id: *id,
                name: name.clone(),
                base: Box::new(f(base)),
                args: args.iter().map(f).collect(),
            },
            Self::Newtype { id, name, base } => Self::Newtype {
                id: *id,
                name: name.clone(),
                base: Box::new(f(base)),
            },
            Self::Opaque { id, name, args } => Self::Opaque {
                id: *id,
                name: name.clone(),
                args: args.iter().map(f).collect(),
            },
            Self::Class {
                id,
                name,
                args,
                nullable,
            } => Self::Class {
                id: *id,
                name: name.clone(),
                args: args.iter().map(f).collect(),
                nullable: *nullable,
            },
            Self::Trait {
                id,
                name,
                args,
                nullable,
            } => Self::Trait {
                id: *id,
                name: name.clone(),
                args: args.iter().map(f).collect(),
                nullable: *nullable,
            },
            Self::Array {
                dims,
                elem,
                nullable,
            } => Self::Array {
                dims: *dims,
                elem: Box::new(f(elem)),
                nullable: *nullable,
            },
            Self::Bool
            | Self::Int
            | Self::Nat
            | Self::Real
            | Self::Fp32
            | Self::Fp64
            | Self::Char
            | Self::BitVec(_)
            | Self::Ordinal
            | Self::Field
            | Self::Object { .. }
            | Self::TypeParam { .. }
            | Self::Proxy(_)
            | Self::Error => self.clone(),
        }
    }

    #[must_use]
    pub fn substitute_params(&self, mapping: &[(u32, Self)]) -> Self {
        if mapping.is_empty() {
            return self.clone();
        }
        match self {
            Self::TypeParam { id, .. } => mapping
                .iter()
                .find(|(pid, _)| pid == id)
                .map_or_else(|| self.clone(), |(_, rep)| rep.clone()),
            _ => self.map_children(&mut |child| child.substitute_params(mapping)),
        }
    }

    #[must_use]
    pub fn substitute_param_opaques(&self, mapping: &[(DefId, Vec<u32>, Self)]) -> Self {
        if mapping.is_empty() {
            return self.clone();
        }
        if let Self::Opaque { id, args, .. } = self
            && let Some((_, tp_ids, rep)) = mapping.iter().find(|(oid, _, _)| oid == id)
        {
            let tp_map: Vec<(u32, Self)> = tp_ids
                .iter()
                .copied()
                .zip(args.iter().map(|a| a.substitute_param_opaques(mapping)))
                .collect();
            return rep.substitute_params(&tp_map);
        }
        self.map_children(&mut |child| child.substitute_param_opaques(mapping))
    }

    #[must_use]
    pub fn substitute_opaques(&self, mapping: &[(DefId, Self)]) -> Self {
        if mapping.is_empty() {
            return self.clone();
        }
        if let Self::Opaque { id, .. } = self
            && let Some((_, rep)) = mapping.iter().find(|(oid, _)| oid == id)
        {
            return rep.clone();
        }
        self.map_children(&mut |child| child.substitute_opaques(mapping))
    }
}

impl fmt::Display for Ty {
    #[allow(clippy::too_many_lines)]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Bool => f.write_str("bool"),
            Self::Int => f.write_str("int"),
            Self::Nat => f.write_str("nat"),
            Self::Real => f.write_str("real"),
            Self::Fp32 => f.write_str("fp32"),
            Self::Fp64 => f.write_str("fp64"),
            Self::Char => f.write_str("char"),
            Self::Seq(t) if matches!(t.as_ref(), Self::Char) => f.write_str("string"),
            Self::Seq(t) => write!(f, "seq<{t}>"),
            Self::Set(t) => write!(f, "set<{t}>"),
            Self::ISet(t) => write!(f, "iset<{t}>"),
            Self::MultiSet(t) => write!(f, "multiset<{t}>"),
            Self::Map(k, v) => write!(f, "map<{k}, {v}>"),
            Self::IMap(k, v) => write!(f, "imap<{k}, {v}>"),
            Self::Tuple(elems) => {
                f.write_str("(")?;
                write_comma_separated(f, elems)?;
                f.write_str(")")
            }
            Self::Ghost(t) => write!(f, "ghost {t}"),
            Self::Arrow { kind, params, ret } => {
                let sym = match kind {
                    ArrowKind::Pure => "->",
                    ArrowKind::Partial => "-->",
                    ArrowKind::Total => "~>",
                };
                // One parameter needs parentheses only if it is an arrow or a tuple itself.
                match params.as_slice() {
                    [p] if !matches!(p.unwrap_ghost(), Self::Arrow { .. } | Self::Tuple(_)) => {
                        write!(f, "{p} {sym} {ret}")
                    }
                    _ => {
                        f.write_str("(")?;
                        write_comma_separated(f, params)?;
                        write!(f, ") {sym} {ret}")
                    }
                }
            }
            Self::Datatype { name, args, .. }
            | Self::Subset { name, args, .. }
            | Self::Opaque { name, args, .. } => {
                f.write_str(name)?;
                write_type_args(f, args)
            }
            Self::Newtype { name, .. } | Self::TypeParam { name, .. } => f.write_str(name),
            Self::Class {
                name,
                args,
                nullable,
                ..
            }
            | Self::Trait {
                name,
                args,
                nullable,
                ..
            } => {
                f.write_str(name)?;
                if *nullable {
                    f.write_str("?")?;
                }
                write_type_args(f, args)
            }
            Self::Array {
                dims,
                elem,
                nullable,
            } => {
                f.write_str("array")?;
                if *dims > 1 {
                    write!(f, "{dims}")?;
                }
                if *nullable {
                    f.write_str("?")?;
                }
                write!(f, "<{elem}>")
            }
            Self::BitVec(w) => write!(f, "bv{w}"),
            Self::Ordinal => f.write_str("ORDINAL"),
            Self::Field => f.write_str("field"),
            Self::Object { nullable } => {
                if *nullable {
                    f.write_str("object?")
                } else {
                    f.write_str("object")
                }
            }
            Self::Proxy(id) => write!(f, "?{id}"),
            Self::Error => f.write_str("<error>"),
        }
    }
}

fn write_comma_separated(f: &mut fmt::Formatter<'_>, tys: &[Ty]) -> fmt::Result {
    for (i, ty) in tys.iter().enumerate() {
        if i > 0 {
            f.write_str(", ")?;
        }
        write!(f, "{ty}")?;
    }
    Ok(())
}

fn write_type_args(f: &mut fmt::Formatter<'_>, args: &[Ty]) -> fmt::Result {
    if args.is_empty() {
        return Ok(());
    }
    f.write_str("<")?;
    write_comma_separated(f, args)?;
    f.write_str(">")
}
