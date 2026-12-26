use bayleaf_core::Span;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
    /// Whether the token is on a later line than the end of the token before it.
    pub after_newline: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TokenKind {
    // Identifiers & literals
    Ident(String),
    IntLit(String),
    RealLit(String),
    StringLit(String, Option<Vec<u16>>),
    VerbatimStringLit(String),
    CharLit(String, Option<u16>),

    // Keywords (alphabetical)
    KwAbstract,
    KwAllocated,
    KwAs,
    KwAssert,
    KwAssigned,
    KwAssume,
    KwBool,
    KwBreak,
    KwBy,
    KwCalc,
    KwCase,
    KwChar,
    KwClass,
    KwCodatatype,
    KwColemma,
    KwConst,
    KwConstructor,
    KwContinue,
    KwCopredicate,
    KwDatatype,
    KwDecreases,
    KwElse,
    KwEnsures,
    KwExists,
    KwExpect,
    KwExport,
    KwExtends,
    KwFalse,
    KwFor,
    KwForall,
    KwFresh,
    KwFunction,
    KwGhost,
    KwGreatest,
    KwIf,
    KwImap,
    KwImport,
    KwIn,
    KwInclude,
    KwInductive,
    KwInt,
    KwInvariant,
    KwIs,
    KwIset,
    KwIterator,
    KwLabel,
    KwLeast,
    KwLemma,
    KwMap,
    KwMatch,
    KwMethod,
    KwModifies,
    KwModify,
    KwModule,
    KwMultiset,
    KwNameonly,
    KwNat,
    KwNew,
    KwNewtype,
    KwNull,
    KwObject,
    KwOld,
    KwOpaque,
    KwOpened,
    KwOrdinal,
    KwPredicate,
    KwPrint,
    KwProvides,
    KwReads,
    KwReal,
    KwRefines,
    KwReplaces,
    KwRequires,
    KwReturn,
    KwReturns,
    KwReveal,
    KwReveals,
    KwSeq,
    KwSet,
    KwStatic,
    KwString,
    KwThen,
    KwThis,
    KwTo,
    KwTrait,
    KwTrue,
    KwTwostate,
    KwType,
    KwUnchanged,
    KwVar,
    KwWhile,
    KwWitness,
    KwYield,
    KwYields,

    // Punctuation & operators
    LParen,
    RParen,
    LBrace,
    LBraceColon, // `{:` without intervening whitespace
    RBrace,
    LBracket,
    RBracket,
    Comma,
    Colon,
    Semi,
    Dot,
    DotDot,
    ColonEq,      // `:=`
    ColonBar,     // `:|`
    ColonMinus,   // `:-`
    ColonColon,   // `::`
    Eq,           // `=`
    EqEq,         // `==`
    Neq,          // `!=`
    Lt,           // `<`
    Le,           // `<=`
    Gt,           // `>`
    Ge,           // `>=`
    Equiv,        // `<==>`
    Implies,      // `==>`
    Explies,      // `<==`
    AndAnd,       // `&&`
    OrOr,         // `||`
    Bang,         // `!`
    BangIn,       // `!in`
    BangBang,     // `!!`
    Arrow,        // `->`
    PartialArrow, // `-->`
    TotalArrow,   // `~>`
    FatArrow,     // `=>`
    Plus,         // `+`
    Minus,        // `-`
    Star,         // `*`
    Slash,        // `/`
    Percent,      // `%`
    Amp,          // `&`
    Pipe,         // `|`
    Caret,        // `^`
    ShiftLeft,    // `<<`
    ShiftRight,   // `>>`
    At,           // `@`
    Hash,         // `#`
    Ellipsis,     // `...`
    Backtick,     // `` ` ``
    Tilde,        // `~`

    /// Text that is not a token, for example `$` or a string literal without an end.
    Invalid,
    Eof,
}

impl TokenKind {
    #[must_use]
    pub fn keyword_from_str(s: &str) -> Option<Self> {
        match s {
            "abstract" => Some(Self::KwAbstract),
            "allocated" => Some(Self::KwAllocated),
            "as" => Some(Self::KwAs),
            "assert" => Some(Self::KwAssert),
            "assigned" => Some(Self::KwAssigned),
            "assume" => Some(Self::KwAssume),
            "bool" => Some(Self::KwBool),
            "break" => Some(Self::KwBreak),
            "by" => Some(Self::KwBy),
            "calc" => Some(Self::KwCalc),
            "case" => Some(Self::KwCase),
            "char" => Some(Self::KwChar),
            "class" => Some(Self::KwClass),
            "codatatype" => Some(Self::KwCodatatype),
            "colemma" => Some(Self::KwColemma),
            "const" => Some(Self::KwConst),
            "constructor" => Some(Self::KwConstructor),
            "continue" => Some(Self::KwContinue),
            "copredicate" => Some(Self::KwCopredicate),
            "datatype" => Some(Self::KwDatatype),
            "decreases" => Some(Self::KwDecreases),
            "else" => Some(Self::KwElse),
            "ensures" => Some(Self::KwEnsures),
            "exists" => Some(Self::KwExists),
            "expect" => Some(Self::KwExpect),
            "export" => Some(Self::KwExport),
            "extends" => Some(Self::KwExtends),
            "false" => Some(Self::KwFalse),
            "for" => Some(Self::KwFor),
            "forall" => Some(Self::KwForall),
            "fresh" => Some(Self::KwFresh),
            "function" => Some(Self::KwFunction),
            "ghost" => Some(Self::KwGhost),
            "greatest" => Some(Self::KwGreatest),
            "if" => Some(Self::KwIf),
            "imap" => Some(Self::KwImap),
            "import" => Some(Self::KwImport),
            "in" => Some(Self::KwIn),
            "include" => Some(Self::KwInclude),
            "inductive" => Some(Self::KwInductive),
            "int" => Some(Self::KwInt),
            "invariant" => Some(Self::KwInvariant),
            "is" => Some(Self::KwIs),
            "iset" => Some(Self::KwIset),
            "iterator" => Some(Self::KwIterator),
            "label" => Some(Self::KwLabel),
            "least" => Some(Self::KwLeast),
            "lemma" => Some(Self::KwLemma),
            "map" => Some(Self::KwMap),
            "match" => Some(Self::KwMatch),
            "method" => Some(Self::KwMethod),
            "modifies" => Some(Self::KwModifies),
            "modify" => Some(Self::KwModify),
            "module" => Some(Self::KwModule),
            "multiset" => Some(Self::KwMultiset),
            "nameonly" => Some(Self::KwNameonly),
            "nat" => Some(Self::KwNat),
            "new" => Some(Self::KwNew),
            "newtype" => Some(Self::KwNewtype),
            "null" => Some(Self::KwNull),
            "object" => Some(Self::KwObject),
            "old" => Some(Self::KwOld),
            "opaque" => Some(Self::KwOpaque),
            "opened" => Some(Self::KwOpened),
            "ORDINAL" => Some(Self::KwOrdinal),
            "predicate" => Some(Self::KwPredicate),
            "print" => Some(Self::KwPrint),
            "provides" => Some(Self::KwProvides),
            "reads" => Some(Self::KwReads),
            "real" => Some(Self::KwReal),
            "refines" => Some(Self::KwRefines),
            "replaces" => Some(Self::KwReplaces),
            "requires" => Some(Self::KwRequires),
            "return" => Some(Self::KwReturn),
            "returns" => Some(Self::KwReturns),
            "reveal" => Some(Self::KwReveal),
            "reveals" => Some(Self::KwReveals),
            "seq" => Some(Self::KwSeq),
            "set" => Some(Self::KwSet),
            "static" => Some(Self::KwStatic),
            "string" => Some(Self::KwString),
            "then" => Some(Self::KwThen),
            "this" => Some(Self::KwThis),
            "to" => Some(Self::KwTo),
            "trait" => Some(Self::KwTrait),
            "true" => Some(Self::KwTrue),
            "twostate" => Some(Self::KwTwostate),
            "type" => Some(Self::KwType),
            "unchanged" => Some(Self::KwUnchanged),
            "var" => Some(Self::KwVar),
            "while" => Some(Self::KwWhile),
            "witness" => Some(Self::KwWitness),
            "yield" => Some(Self::KwYield),
            "yields" => Some(Self::KwYields),
            _ => None,
        }
    }
}

/// Operators and punctuation; longer spellings precede their prefixes (longest match wins).
pub(crate) const OPERATORS: &[(&str, TokenKind)] = &[
    ("<==>", TokenKind::Equiv),
    ("==>", TokenKind::Implies),
    ("<==", TokenKind::Explies),
    ("-->", TokenKind::PartialArrow),
    ("...", TokenKind::Ellipsis),
    ("!in", TokenKind::BangIn),
    ("&&", TokenKind::AndAnd),
    ("||", TokenKind::OrOr),
    ("==", TokenKind::EqEq),
    ("!=", TokenKind::Neq),
    ("<=", TokenKind::Le),
    (">=", TokenKind::Ge),
    (":=", TokenKind::ColonEq),
    (":|", TokenKind::ColonBar),
    (":-", TokenKind::ColonMinus),
    ("::", TokenKind::ColonColon),
    ("..", TokenKind::DotDot),
    ("->", TokenKind::Arrow),
    ("~>", TokenKind::TotalArrow),
    ("=>", TokenKind::FatArrow),
    ("!!", TokenKind::BangBang),
    ("<<", TokenKind::ShiftLeft),
    (">>", TokenKind::ShiftRight),
    ("{:", TokenKind::LBraceColon),
    ("(", TokenKind::LParen),
    (")", TokenKind::RParen),
    ("{", TokenKind::LBrace),
    ("}", TokenKind::RBrace),
    ("[", TokenKind::LBracket),
    ("]", TokenKind::RBracket),
    (",", TokenKind::Comma),
    (":", TokenKind::Colon),
    (";", TokenKind::Semi),
    (".", TokenKind::Dot),
    ("=", TokenKind::Eq),
    ("<", TokenKind::Lt),
    (">", TokenKind::Gt),
    ("!", TokenKind::Bang),
    ("+", TokenKind::Plus),
    ("-", TokenKind::Minus),
    ("*", TokenKind::Star),
    ("/", TokenKind::Slash),
    ("%", TokenKind::Percent),
    ("&", TokenKind::Amp),
    ("|", TokenKind::Pipe),
    ("^", TokenKind::Caret),
    ("@", TokenKind::At),
    ("#", TokenKind::Hash),
    ("`", TokenKind::Backtick),
    ("~", TokenKind::Tilde),
];

/// The spelling of an operator or punctuation token.
pub(crate) fn operator_text(kind: &TokenKind) -> Option<&'static str> {
    OPERATORS
        .iter()
        .find(|(_, op)| op == kind)
        .map(|(text, _)| *text)
}
