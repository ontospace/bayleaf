use std::fmt;

use bayleaf_syntax::ArrowKind;

/// Stable definition identifier assigned by [`bayleaf_resolve`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct DefId(pub u32);

/// Stable local/parameter variable identifier within a callable or expression scope.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct LocalId(pub u32);

/// Resolved Dafny type.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Ty {
    Bool,
    Int,
    Nat,
    Real,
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
            Self::Seq(t) => Self::Seq(Box::new(t.substitute_params(mapping))),
            Self::Set(t) => Self::Set(Box::new(t.substitute_params(mapping))),
            Self::ISet(t) => Self::ISet(Box::new(t.substitute_params(mapping))),
            Self::MultiSet(t) => Self::MultiSet(Box::new(t.substitute_params(mapping))),
            Self::Map(k, v) => Self::Map(
                Box::new(k.substitute_params(mapping)),
                Box::new(v.substitute_params(mapping)),
            ),
            Self::IMap(k, v) => Self::IMap(
                Box::new(k.substitute_params(mapping)),
                Box::new(v.substitute_params(mapping)),
            ),
            Self::Tuple(elems) => {
                Self::Tuple(elems.iter().map(|e| e.substitute_params(mapping)).collect())
            }
            Self::Ghost(t) => Self::Ghost(Box::new(t.substitute_params(mapping))),
            Self::Arrow { kind, params, ret } => Self::Arrow {
                kind: *kind,
                params: params
                    .iter()
                    .map(|p| p.substitute_params(mapping))
                    .collect(),
                ret: Box::new(ret.substitute_params(mapping)),
            },
            Self::Datatype { id, name, args } => Self::Datatype {
                id: *id,
                name: name.clone(),
                args: args.iter().map(|a| a.substitute_params(mapping)).collect(),
            },
            Self::Subset {
                id,
                name,
                base,
                args,
            } => Self::Subset {
                id: *id,
                name: name.clone(),
                base: Box::new(base.substitute_params(mapping)),
                args: args.iter().map(|a| a.substitute_params(mapping)).collect(),
            },
            Self::Newtype { id, name, base } => Self::Newtype {
                id: *id,
                name: name.clone(),
                base: Box::new(base.substitute_params(mapping)),
            },
            Self::Opaque { id, name, args } => Self::Opaque {
                id: *id,
                name: name.clone(),
                args: args.iter().map(|a| a.substitute_params(mapping)).collect(),
            },
            Self::Class {
                id,
                name,
                args,
                nullable,
            } => Self::Class {
                id: *id,
                name: name.clone(),
                args: args.iter().map(|a| a.substitute_params(mapping)).collect(),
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
                args: args.iter().map(|a| a.substitute_params(mapping)).collect(),
                nullable: *nullable,
            },
            Self::Array {
                dims,
                elem,
                nullable,
            } => Self::Array {
                dims: *dims,
                elem: Box::new(elem.substitute_params(mapping)),
                nullable: *nullable,
            },
            other => other.clone(),
        }
    }

    #[must_use]
    #[allow(clippy::too_many_lines)]
    pub fn substitute_param_opaques(&self, mapping: &[(DefId, Vec<u32>, Self)]) -> Self {
        if mapping.is_empty() {
            return self.clone();
        }
        match self {
            Self::Opaque { id, args, name } => {
                if let Some((_, tp_ids, rep)) = mapping.iter().find(|(oid, _, _)| oid == id) {
                    let tp_map: Vec<(u32, Self)> = tp_ids
                        .iter()
                        .copied()
                        .zip(args.iter().map(|a| a.substitute_param_opaques(mapping)))
                        .collect();
                    rep.substitute_params(&tp_map)
                } else {
                    Self::Opaque {
                        id: *id,
                        name: name.clone(),
                        args: args
                            .iter()
                            .map(|a| a.substitute_param_opaques(mapping))
                            .collect(),
                    }
                }
            }
            Self::Seq(t) => Self::Seq(Box::new(t.substitute_param_opaques(mapping))),
            Self::Set(t) => Self::Set(Box::new(t.substitute_param_opaques(mapping))),
            Self::ISet(t) => Self::ISet(Box::new(t.substitute_param_opaques(mapping))),
            Self::MultiSet(t) => Self::MultiSet(Box::new(t.substitute_param_opaques(mapping))),
            Self::Map(k, v) => Self::Map(
                Box::new(k.substitute_param_opaques(mapping)),
                Box::new(v.substitute_param_opaques(mapping)),
            ),
            Self::IMap(k, v) => Self::IMap(
                Box::new(k.substitute_param_opaques(mapping)),
                Box::new(v.substitute_param_opaques(mapping)),
            ),
            Self::Tuple(elems) => Self::Tuple(
                elems
                    .iter()
                    .map(|e| e.substitute_param_opaques(mapping))
                    .collect(),
            ),
            Self::Ghost(t) => Self::Ghost(Box::new(t.substitute_param_opaques(mapping))),
            Self::Arrow { kind, params, ret } => Self::Arrow {
                kind: *kind,
                params: params
                    .iter()
                    .map(|p| p.substitute_param_opaques(mapping))
                    .collect(),
                ret: Box::new(ret.substitute_param_opaques(mapping)),
            },
            Self::Datatype { id, name, args } => Self::Datatype {
                id: *id,
                name: name.clone(),
                args: args
                    .iter()
                    .map(|a| a.substitute_param_opaques(mapping))
                    .collect(),
            },
            Self::Subset {
                id,
                name,
                base,
                args,
            } => Self::Subset {
                id: *id,
                name: name.clone(),
                base: Box::new(base.substitute_param_opaques(mapping)),
                args: args
                    .iter()
                    .map(|a| a.substitute_param_opaques(mapping))
                    .collect(),
            },
            Self::Newtype { id, name, base } => Self::Newtype {
                id: *id,
                name: name.clone(),
                base: Box::new(base.substitute_param_opaques(mapping)),
            },
            Self::Class {
                id,
                name,
                args,
                nullable,
            } => Self::Class {
                id: *id,
                name: name.clone(),
                args: args
                    .iter()
                    .map(|a| a.substitute_param_opaques(mapping))
                    .collect(),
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
                args: args
                    .iter()
                    .map(|a| a.substitute_param_opaques(mapping))
                    .collect(),
                nullable: *nullable,
            },
            Self::Array {
                dims,
                elem,
                nullable,
            } => Self::Array {
                dims: *dims,
                elem: Box::new(elem.substitute_param_opaques(mapping)),
                nullable: *nullable,
            },
            _ => self.clone(),
        }
    }

    #[must_use]
    pub fn substitute_opaques(&self, mapping: &[(DefId, Self)]) -> Self {
        if mapping.is_empty() {
            return self.clone();
        }
        match self {
            Self::Opaque { id, args, .. } => mapping.iter().find(|(oid, _)| oid == id).map_or_else(
                || Self::Opaque {
                    id: *id,
                    name: match self {
                        Self::Opaque { name, .. } => name.clone(),
                        _ => String::new(),
                    },
                    args: args.iter().map(|a| a.substitute_opaques(mapping)).collect(),
                },
                |(_, rep)| rep.clone(),
            ),
            Self::Seq(t) => Self::Seq(Box::new(t.substitute_opaques(mapping))),
            Self::Set(t) => Self::Set(Box::new(t.substitute_opaques(mapping))),
            Self::ISet(t) => Self::ISet(Box::new(t.substitute_opaques(mapping))),
            Self::MultiSet(t) => Self::MultiSet(Box::new(t.substitute_opaques(mapping))),
            Self::Map(k, v) => Self::Map(
                Box::new(k.substitute_opaques(mapping)),
                Box::new(v.substitute_opaques(mapping)),
            ),
            Self::IMap(k, v) => Self::IMap(
                Box::new(k.substitute_opaques(mapping)),
                Box::new(v.substitute_opaques(mapping)),
            ),
            Self::Tuple(elems) => Self::Tuple(
                elems
                    .iter()
                    .map(|e| e.substitute_opaques(mapping))
                    .collect(),
            ),
            Self::Ghost(t) => Self::Ghost(Box::new(t.substitute_opaques(mapping))),
            Self::Arrow { kind, params, ret } => Self::Arrow {
                kind: *kind,
                params: params
                    .iter()
                    .map(|p| p.substitute_opaques(mapping))
                    .collect(),
                ret: Box::new(ret.substitute_opaques(mapping)),
            },
            Self::Datatype { id, name, args } => Self::Datatype {
                id: *id,
                name: name.clone(),
                args: args.iter().map(|a| a.substitute_opaques(mapping)).collect(),
            },
            Self::Subset {
                id,
                name,
                base,
                args,
            } => Self::Subset {
                id: *id,
                name: name.clone(),
                base: Box::new(base.substitute_opaques(mapping)),
                args: args.iter().map(|a| a.substitute_opaques(mapping)).collect(),
            },
            Self::Newtype { id, name, base } => Self::Newtype {
                id: *id,
                name: name.clone(),
                base: Box::new(base.substitute_opaques(mapping)),
            },
            Self::Class {
                id,
                name,
                args,
                nullable,
            } => Self::Class {
                id: *id,
                name: name.clone(),
                args: args.iter().map(|a| a.substitute_opaques(mapping)).collect(),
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
                args: args.iter().map(|a| a.substitute_opaques(mapping)).collect(),
                nullable: *nullable,
            },
            Self::Array {
                dims,
                elem,
                nullable,
            } => Self::Array {
                dims: *dims,
                elem: Box::new(elem.substitute_opaques(mapping)),
                nullable: *nullable,
            },
            other => other.clone(),
        }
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
                for (i, e) in elems.iter().enumerate() {
                    if i > 0 {
                        f.write_str(", ")?;
                    }
                    write!(f, "{e}")?;
                }
                f.write_str(")")
            }
            Self::Ghost(t) => write!(f, "ghost {t}"),
            Self::Arrow { kind, params, ret } => {
                let sym = match kind {
                    ArrowKind::Pure => "->",
                    ArrowKind::Partial => "-->",
                    ArrowKind::Total => "~>",
                };
                f.write_str("(")?;
                for (i, p) in params.iter().enumerate() {
                    if i > 0 {
                        f.write_str(", ")?;
                    }
                    write!(f, "{p}")?;
                }
                write!(f, ") {sym} {ret}")
            }
            Self::Datatype { name, args, .. }
            | Self::Subset { name, args, .. }
            | Self::Opaque { name, args, .. } => {
                f.write_str(name)?;
                if !args.is_empty() {
                    f.write_str("<")?;
                    for (i, a) in args.iter().enumerate() {
                        if i > 0 {
                            f.write_str(", ")?;
                        }
                        write!(f, "{a}")?;
                    }
                    f.write_str(">")?;
                }
                Ok(())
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
                if !args.is_empty() {
                    f.write_str("<")?;
                    for (i, a) in args.iter().enumerate() {
                        if i > 0 {
                            f.write_str(", ")?;
                        }
                        write!(f, "{a}")?;
                    }
                    f.write_str(">")?;
                }
                Ok(())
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
