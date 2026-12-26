use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet, VecDeque};

use bayleaf_core::{FileId, Span};
use bayleaf_resolve::hir::{
    ConstHir, DatatypeCtorHir, DatatypeFieldHir, FunctionHir, MethodHir, TypedAssignLhs,
    TypedAssignRhs, TypedExpr, TypedExprKind, TypedPattern, TypedStmt, TypedStmtKind, TypedVarInit,
    TypedWitness, VarDeclHir,
};
use bayleaf_resolve::types::{DefId, LocalId, Ty};
use bayleaf_syntax::BinOp;

use crate::compile_errors::{Pass, Refusal};
use crate::dast::{
    CompiledProgram, const_is_compiled, func_is_compiled, method_is_compiled, qual_type_name,
    sanitize_ident,
};

pub const RUST_RESERVED: &[&str] = &[
    "as",
    "async",
    "await",
    "become",
    "box",
    "break",
    "const",
    "continue",
    "crate",
    "do",
    "dyn",
    "else",
    "enum",
    "extern",
    "false",
    "final",
    "fn",
    "for",
    "gen",
    "if",
    "impl",
    "in",
    "let",
    "loop",
    "macro",
    "match",
    "mod",
    "move",
    "mut",
    "override",
    "priv",
    "pub",
    "ref",
    "return",
    "self",
    "Self",
    "static",
    "struct",
    "super",
    "trait",
    "true",
    "try",
    "type",
    "typeof",
    "unsafe",
    "unsized",
    "use",
    "virtual",
    "where",
    "while",
    "yield",
    "abstract",
    "bool",
    "char",
    "i128",
    "u128",
    "f64",
    "usize",
    "Box",
    "Option",
    "Some",
    "None",
    "Result",
    "Ok",
    "Err",
    "Vec",
    "String",
    "Rc",
    "RefCell",
    "BTreeMap",
    "BTreeSet",
    "Ordering",
    "Default",
    "Clone",
    "Copy",
    "PartialEq",
    "Eq",
    "PartialOrd",
    "Ord",
    "main",
    "DafnyPrint",
    "DafnyFmt",
    "DafnyRef",
    "DafnyReal",
    "DafnyMultiSet",
    "dafny_div",
    "dafny_mod",
    "dafny_seq_concat",
    "dafny_seq_slice",
    "dafny_seq_update",
    "dafny_set_union",
    "dafny_set_inter",
    "dafny_set_diff",
    "dafny_map_union",
    "dafny_map_diff",
    "dafny_map_update",
    "dafny_Main",
    "DafnyFn",
    "DafnyClassName",
    "Add",
    "Any",
    "AsMut",
    "AsRef",
    "DAFNY_OPTIMIZE_WRAPPERS",
    "DAFNY_UNICODE_CHAR",
    "DafnyBigInt",
    "DafnyCo",
    "DafnyCoState",
    "DafnyDyn",
    "DafnyFmtRaw",
    "DafnyInt",
    "DafnyMdArray",
    "DafnyObject",
    "DafnyRefDyn",
    "DafnyTables",
    "DafnyValDyn",
    "Debug",
    "Display",
    "Div",
    "DoubleEndedIterator",
    "Drop",
    "ExactSizeIterator",
    "Extend",
    "Fn",
    "FnMut",
    "FnOnce",
    "From",
    "FromIterator",
    "HashSet",
    "Into",
    "IntoIterator",
    "Iterator",
    "Mul",
    "Send",
    "Sized",
    "Sub",
    "Sync",
    "ToOwned",
    "ToString",
    "TryFrom",
    "TryInto",
    "Unpin",
    "alloc",
    "core",
    "dafny_coerce_any",
    "dafny_default_val",
    "dafny_no_tables",
    "drop",
    "f32",
    "fmt",
    "i16",
    "i32",
    "i64",
    "i8",
    "isize",
    "std",
    "str",
    "u16",
    "u32",
    "u64",
    "u8",
    "write_dafny_char_escaped",
    "dafny_entry",
];

pub const GO_RESERVED: &[&str] = &[
    "break",
    "case",
    "chan",
    "const",
    "continue",
    "default",
    "defer",
    "else",
    "fallthrough",
    "for",
    "func",
    "go",
    "goto",
    "if",
    "import",
    "interface",
    "map",
    "package",
    "range",
    "return",
    "select",
    "struct",
    "switch",
    "type",
    "var",
    "true",
    "false",
    "nil",
    "iota",
    "any",
    "bool",
    "byte",
    "comparable",
    "complex64",
    "complex128",
    "error",
    "float32",
    "float64",
    "int",
    "int8",
    "int16",
    "int32",
    "int64",
    "rune",
    "string",
    "uint",
    "uint8",
    "uint16",
    "uint32",
    "uint64",
    "uintptr",
    "append",
    "cap",
    "clear",
    "close",
    "complex",
    "copy",
    "delete",
    "imag",
    "len",
    "make",
    "max",
    "min",
    "new",
    "panic",
    "print",
    "println",
    "real",
    "recover",
    "fmt",
    "math",
    "os",
    "reflect",
    "main",
    "DafnyTuple",
    "dafnyDiv",
    "dafnyMod",
    "dafnyPrint",
    "dafnyEq",
    "dafnySeqPrefix",
    "DafnyMain",
    "DafnyAdd",
    "DafnyArray",
    "DafnyAsReal",
    "DafnyAsStr",
    "DafnyBigInt",
    "DafnyBigIntHex",
    "DafnyBool",
    "DafnyBvMask",
    "DafnyBvRotl",
    "DafnyBvRotr",
    "DafnyCatchHalt",
    "DafnyChar",
    "DafnyCharCode",
    "DafnyCmp",
    "DafnyDisjoint",
    "DafnyDiv",
    "DafnyDt",
    "DafnyEq",
    "DafnyEscapeChar",
    "DafnyExit",
    "DafnyFn",
    "DafnyForce",
    "DafnyHalt",
    "DafnyHas",
    "DafnyInt",
    "DafnyIsIntLike",
    "DafnyIsTypeObj",
    "DafnyIter",
    "DafnyIterColl",
    "DafnyLazy",
    "DafnyLen",
    "DafnyLess",
    "DafnyMainArgs",
    "DafnyMap",
    "DafnyMapFromPairs",
    "DafnyMod",
    "DafnyModNative",
    "DafnyMul",
    "DafnyMultiSet",
    "DafnyMultiSetFromItems",
    "DafnyMultiSetFromIter",
    "DafnyNewIter",
    "DafnyNewTuple",
    "DafnyObject",
    "DafnyPair",
    "DafnyPrint",
    "DafnyPrintStr",
    "DafnyReal",
    "DafnyRealFromStr",
    "DafnySeq",
    "DafnySeqAt",
    "DafnySeqFromItems",
    "DafnySeqPrefix",
    "DafnySeqSlice",
    "DafnySeqUpdate",
    "DafnySet",
    "DafnySetFromItems",
    "DafnyStr",
    "DafnyStrFromSeq",
    "DafnyStrFromString",
    "DafnyStrFromUnits",
    "DafnyStrRaw",
    "DafnySub",
    "DafnyToString",
    "DafnyTry",
    "dafnyKeyHash",
    "IDafnyTyped",
    "NewDafnyArrayEmpty",
    "NewDafnyFn",
    "NewDafnyLazy",
    "NewDafnyMap",
    "NewDafnyMultiSet",
    "NewDafnyReal",
    "NewDafnySet",
    "_optimizeWrappers",
    "_unicodeChar",
    "big",
    "dafnyAddCount",
    "dafnyPut",
    "init",
    "strings",
    "utf16",
    "dafnyUnwrap",
];

pub const JAVA_RESERVED: &[&str] = &[
    "abstract",
    "assert",
    "boolean",
    "break",
    "byte",
    "case",
    "catch",
    "char",
    "class",
    "const",
    "continue",
    "default",
    "do",
    "double",
    "else",
    "enum",
    "extends",
    "final",
    "finally",
    "float",
    "for",
    "goto",
    "if",
    "implements",
    "import",
    "instanceof",
    "int",
    "interface",
    "long",
    "native",
    "new",
    "package",
    "private",
    "protected",
    "public",
    "return",
    "short",
    "static",
    "strictfp",
    "super",
    "switch",
    "synchronized",
    "this",
    "throw",
    "throws",
    "transient",
    "try",
    "void",
    "volatile",
    "while",
    "true",
    "false",
    "null",
    "var",
    "record",
    "sealed",
    "permits",
    "yield",
    "_",
    "Object",
    "String",
    "Boolean",
    "Character",
    "Double",
    "BigInteger",
    "List",
    "ArrayList",
    "Set",
    "LinkedHashSet",
    "Map",
    "LinkedHashMap",
    "Arrays",
    "Objects",
    "System",
    "Throwable",
    "AssertionError",
    "Math",
    "DafnyTuple",
    "DafnyMultiSet",
    "main",
    "_dafnyStr",
    "_dafnyPrint",
    "_dafnyDiv",
    "_dafnyMod",
    "_dafnySeqPrefix",
    "_dafnySeqConcat",
    "_dafnySeqSlice",
    "_dafnySeqUpdate",
    "_dafnySetUnion",
    "_dafnySetInter",
    "_dafnySetDiff",
    "_dafnyMapUnion",
    "_dafnyMapDiff",
    "_dafnyMapUpdate",
    "dafnyMain",
    "Byte",
    "CharSequence",
    "Class",
    "Comparable",
    "DafnyAdd",
    "DafnyArray",
    "DafnyAsReal",
    "DafnyAsStr",
    "DafnyBool",
    "DafnyBvMask",
    "DafnyBvRotl",
    "DafnyBvRotr",
    "DafnyCall",
    "DafnyChar",
    "DafnyCharCode",
    "DafnyCharIter",
    "DafnyCmp",
    "DafnyDisjoint",
    "DafnyDiv",
    "DafnyDt",
    "DafnyEq",
    "DafnyFn",
    "DafnyForce",
    "DafnyHalt",
    "DafnyHas",
    "DafnyHash",
    "DafnyHashFields",
    "DafnyHashOrder",
    "DafnyHashPairs",
    "DafnyInt",
    "DafnyUnsigned",
    "DafnySameReals",
    "DafnyKeyBox",
    "DafnyKeyEq",
    "DafnyKeyHash",
    "DafnyIntAll",
    "DafnyIntDown",
    "DafnyIntUp",
    "DafnyIsTypeObj",
    "DafnyIterColl",
    "DafnyLazy",
    "DafnyLen",
    "DafnyLess",
    "DafnyMain",
    "DafnyMainArgs",
    "DafnyMap",
    "DafnyMod",
    "DafnyMul",
    "DafnyPair",
    "DafnyPrint",
    "DafnyPrintStr",
    "DafnyReal",
    "DafnyRunMain",
    "DafnySeq",
    "DafnySeqAt",
    "DafnySeqPrefix",
    "DafnySeqSlice",
    "DafnySeqUpdate",
    "DafnySet",
    "DafnyStr",
    "DafnyStrRaw",
    "DafnySub",
    "DafnyThunk",
    "DafnyToString",
    "Error",
    "Exception",
    "Float",
    "FunctionalInterface",
    "HashKey",
    "HashMap",
    "HashSet",
    "IDafnyTyped",
    "Integer",
    "Iterable",
    "Iterator",
    "Long",
    "Number",
    "Override",
    "Runnable",
    "RuntimeException",
    "Short",
    "StringBuilder",
    "Thread",
    "Void",
    "_optimizeWrappers",
    "_unicodeChar",
    "clone",
    "equals",
    "finalize",
    "getClass",
    "hashCode",
    "notify",
    "notifyAll",
    "toString",
    "wait",
    "_dafnyUnwrap",
    "DafnyIsText",
];

pub const CS_RESERVED: &[&str] = &[
    "abstract",
    "as",
    "base",
    "bool",
    "break",
    "byte",
    "case",
    "catch",
    "char",
    "checked",
    "class",
    "const",
    "continue",
    "decimal",
    "default",
    "delegate",
    "do",
    "double",
    "else",
    "enum",
    "event",
    "explicit",
    "extern",
    "false",
    "finally",
    "fixed",
    "float",
    "for",
    "foreach",
    "goto",
    "if",
    "implicit",
    "in",
    "int",
    "interface",
    "internal",
    "is",
    "lock",
    "long",
    "namespace",
    "new",
    "null",
    "object",
    "operator",
    "out",
    "override",
    "params",
    "private",
    "protected",
    "public",
    "readonly",
    "ref",
    "return",
    "sbyte",
    "sealed",
    "short",
    "sizeof",
    "stackalloc",
    "static",
    "string",
    "struct",
    "switch",
    "this",
    "throw",
    "true",
    "try",
    "typeof",
    "uint",
    "ulong",
    "unchecked",
    "unsafe",
    "ushort",
    "using",
    "virtual",
    "void",
    "volatile",
    "while",
    "var",
    "record",
    "dynamic",
    "nint",
    "nuint",
    "async",
    "await",
    "yield",
    "nameof",
    "when",
    "where",
    "with",
    "BigInteger",
    "List",
    "HashSet",
    "Dictionary",
    "Console",
    "Exception",
    "Math",
    "DafnyProgram",
    "DafnyTuple",
    "DafnyMultiSet",
    "DafnyStr",
    "DafnyPrint",
    "DafnyDiv",
    "DafnyMod",
    "DafnyHalt",
    "DafnyCatchHalt",
    "DafnyRunMain",
    "DafnyMainArgs",
    "DafnyTry",
    "DafnyEq",
    "DafnySeqPrefix",
    "DafnyMain",
    "Main",
    "Action",
    "Array",
    "Attribute",
    "Call",
    "Code",
    "Codes",
    "Convert",
    "DafnyAdd",
    "DafnyArray",
    "DafnyAsReal",
    "DafnyAsStr",
    "DafnyBool",
    "DafnyBvMask",
    "DafnyBvRotl",
    "DafnyBvRotr",
    "DafnyChar",
    "DafnyCharCode",
    "DafnyCharIter",
    "DafnyCmp",
    "DafnyDisjoint",
    "DafnyDt",
    "DafnyFn",
    "DafnyForce",
    "DafnyHas",
    "DafnyHash",
    "DafnyHashFields",
    "DafnyHashOrder",
    "DafnyHashPairs",
    "DafnyInt",
    "DafnySameReals",
    "DafnyKeyBox",
    "DafnyKeyEq",
    "DafnyKeyHash",
    "DafnyIntAll",
    "DafnyIntDown",
    "DafnyIntUp",
    "DafnyIsTypeObj",
    "DafnyIterColl",
    "DafnyLazy",
    "DafnyLen",
    "DafnyLess",
    "DafnyMap",
    "DafnyMul",
    "DafnyPrintStr",
    "DafnyReal",
    "DafnySeq",
    "DafnySeqAt",
    "DafnySeqSlice",
    "DafnySeqUpdate",
    "DafnySet",
    "DafnyStrRaw",
    "DafnySub",
    "DafnyToString",
    "Data",
    "Den",
    "Dims",
    "Display",
    "Elems",
    "Entries",
    "Environment",
    "Equals",
    "Finalize",
    "Func",
    "Function",
    "GetHashCode",
    "GetType",
    "IDafnyTyped",
    "IEnumerable",
    "IEnumerator",
    "Key",
    "KeyValuePair",
    "MemberwiseClone",
    "Num",
    "Object",
    "Pairs",
    "Random",
    "ReferenceEquals",
    "String",
    "StringBuilder",
    "System",
    "ToString",
    "Tuple",
    "Type",
    "_optimizeWrappers",
    "_unicodeChar",
    "_dafnyUnwrap",
];

pub const JS_RESERVED: &[&str] = &[
    "abstract",
    "arguments",
    "await",
    "boolean",
    "break",
    "byte",
    "case",
    "catch",
    "char",
    "class",
    "const",
    "continue",
    "debugger",
    "default",
    "delete",
    "do",
    "double",
    "else",
    "enum",
    "eval",
    "export",
    "extends",
    "false",
    "final",
    "finally",
    "float",
    "for",
    "function",
    "goto",
    "if",
    "implements",
    "import",
    "in",
    "instanceof",
    "int",
    "interface",
    "let",
    "long",
    "native",
    "new",
    "null",
    "package",
    "private",
    "protected",
    "public",
    "return",
    "short",
    "static",
    "super",
    "switch",
    "synchronized",
    "this",
    "throw",
    "throws",
    "transient",
    "true",
    "try",
    "typeof",
    "undefined",
    "var",
    "void",
    "volatile",
    "while",
    "with",
    "yield",
    "_dafny",
    "Array",
    "BigInt",
    "Error",
    "Math",
    "Number",
    "Object",
    "String",
    "console",
    "process",
    "dafny_Main",
    "Set",
    "Map",
    "BigInt",
    "Boolean",
    "Symbol",
    "Function",
    "constructor",
    "HaltException",
    "Infinity",
    "MainArgs",
    "NaN",
    "Proxy",
    "RangeError",
    "Reflect",
    "RegExp",
    "TypeError",
    "WeakMap",
    "ZERO",
    "__proto__",
    "exports",
    "globalThis",
    "hasOwnProperty",
    "module",
    "prototype",
    "require",
    "toString",
    "valueOf",
];

/// The words that Dafny renames in Python and that can be the name of a Dafny constant.
pub const DAFNY_PY_RENAMED: &[&str] = &[
    "False",
    "None",
    "True",
    "abs",
    "aiter",
    "all",
    "and",
    "anext",
    "any",
    "ascii",
    "async",
    "await",
    "bin",
    "breakpoint",
    "bytearray",
    "bytes",
    "callable",
    "chr",
    "classmethod",
    "compile",
    "complex",
    "def",
    "del",
    "delattr",
    "dict",
    "dir",
    "divmod",
    "elif",
    "enumerate",
    "eval",
    "except",
    "exec",
    "filter",
    "finally",
    "float",
    "format",
    "from",
    "frozenset",
    "getattr",
    "global",
    "globals",
    "hasattr",
    "hash",
    "help",
    "hex",
    "id",
    "input",
    "isinstance",
    "issubclass",
    "lambda",
    "len",
    "list",
    "locals",
    "max",
    "memoryview",
    "min",
    "next",
    "nonlocal",
    "not",
    "oct",
    "open",
    "or",
    "ord",
    "pass",
    "pow",
    "property",
    "raise",
    "range",
    "repr",
    "reversed",
    "round",
    "setattr",
    "slice",
    "sorted",
    "staticmethod",
    "str",
    "sum",
    "super",
    "try",
    "tuple",
    "vars",
    "with",
    "zip",
];

pub const PY_RESERVED: &[&str] = &[
    "False",
    "None",
    "True",
    "and",
    "as",
    "assert",
    "async",
    "await",
    "break",
    "self",
    "class",
    "continue",
    "def",
    "del",
    "elif",
    "else",
    "except",
    "finally",
    "for",
    "from",
    "global",
    "if",
    "import",
    "in",
    "is",
    "lambda",
    "nonlocal",
    "not",
    "or",
    "pass",
    "raise",
    "return",
    "try",
    "while",
    "with",
    "yield",
    "match",
    "case",
    "object",
    "int",
    "float",
    "bool",
    "str",
    "list",
    "tuple",
    "frozenset",
    "dict",
    "len",
    "range",
    "ord",
    "chr",
    "isinstance",
    "abs",
    "sorted",
    "print",
    "max",
    "min",
    "sum",
    "sys",
    "math",
    "dataclass",
    "replace",
    "_DafnyArray",
    "_DafnyMultiSet",
    "_dafny_str",
    "_dafny_print",
    "_dafny_div",
    "_dafny_mod",
    "_DafnyHalt",
    "_dafny_expect",
    "_dafny_main_arg",
    "_dafny_run_main",
    "_dafny_seq_update",
    "_dafny_seq_prefix",
    "_dafny_map_update",
    "dafny_Main",
];

/// Buffered indentation-aware source code writer.
pub struct CodeWriter {
    out: String,
    indent: usize,
    indent_unit: &'static str,
}

impl CodeWriter {
    #[must_use]
    pub fn new(indent_unit: &'static str, capacity: usize) -> Self {
        Self {
            out: String::with_capacity(capacity),
            indent: 0,
            indent_unit,
        }
    }

    pub fn line(&mut self, s: &str) {
        for _ in 0..self.indent {
            self.out.push_str(self.indent_unit);
        }
        self.out.push_str(s);
        self.out.push('\n');
    }

    pub fn push_str(&mut self, s: &str) {
        self.out.push_str(s);
    }

    pub fn blank(&mut self) {
        self.out.push('\n');
    }

    pub fn indent(&mut self) {
        self.indent += 1;
    }

    pub fn dedent(&mut self) {
        self.indent = self.indent.saturating_sub(1);
    }

    #[must_use]
    pub const fn len(&self) -> usize {
        self.out.len()
    }

    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.out.is_empty()
    }

    #[must_use]
    pub fn finish(self) -> String {
        self.out
    }
}

/// Language-specific naming and formatting configuration for [`CodegenCtx`].
#[derive(Debug, Clone, Copy)]
pub struct NamingConfig {
    pub reserved: &'static [&'static str],
    pub main_name: &'static str,
    pub indent_unit: &'static str,
    pub fn_prefix: &'static str,
    pub method_prefix: &'static str,
    pub const_prefix: &'static str,
    pub top_level_static_members: bool,
    pub top_level_datatype_members: bool,
}

/// Active loop/label frame used for `break` / `continue` lowering.
#[derive(Debug, Clone)]
pub struct LoopFrame {
    pub dafny_label: Option<String>,
    pub break_label: String,
    pub continue_label: String,
    pub is_loop: bool,
    pub is_rust_for_step: bool,
    /// Set when a `break` or `continue` names this frame, so a target can omit unused labels.
    pub is_targeted: bool,
}

/// Shared code generation context across all 6 target backends.
pub struct CodegenCtx<'a> {
    pub cp: &'a CompiledProgram<'a>,
    pub reserved: &'static [&'static str],
    pub type_names: HashMap<DefId, String>,
    pub fn_names: HashMap<DefId, String>,
    pub method_names: HashMap<DefId, String>,
    pub const_names: HashMap<DefId, String>,
    pub locals: HashMap<LocalId, String>,
    pub local_aliases: HashMap<LocalId, LocalId>,
    pub reachable: HashSet<DefId>,
    pub loop_stack: Vec<LoopFrame>,
    pub proxy_type_params: HashMap<u32, String>,
    pub tp_subst: HashMap<u32, Ty>,
    pub tmp_counter: usize,
    pub writer: CodeWriter,
    /// The declaration or the statement that the generator emits now.
    pub at: Cell<Span>,
    /// Whether the declaration has a type that the target does not support.
    pub type_refused: Cell<bool>,
    /// The constructs that Dafny does not compile to the target.
    pub refusals: RefCell<Vec<Refusal>>,
    fn_prefix: &'static str,
    method_prefix: &'static str,
    const_prefix: &'static str,
}

impl<'a> CodegenCtx<'a> {
    #[must_use]
    pub fn new(cp: &'a CompiledProgram<'a>, cfg: NamingConfig) -> Self {
        let mut top_used = HashSet::new();
        let mut member_used: HashMap<DefId, HashSet<String>> = HashMap::new();

        let mut type_names = collect_type_names(cp, cfg.reserved, &mut top_used);
        let mut const_names = collect_const_names(cp, &type_names, cfg.reserved, &mut top_used);
        let mut fn_names = collect_fn_names(cp, &type_names, cfg, &mut top_used, &mut member_used);
        let mut method_names =
            collect_method_names(cp, &type_names, cfg, &mut top_used, &mut member_used);
        let mut reachable = compute_reachable_included(cp);
        // The code of a replaced module is that of its replacement.
        for (from, to) in &cp.program.replaced_defs {
            for names in [
                &mut type_names,
                &mut const_names,
                &mut fn_names,
                &mut method_names,
            ] {
                if let Some(name) = names.get(to).cloned() {
                    names.insert(*from, name);
                }
            }
            if reachable.remove(from) {
                reachable.insert(*to);
            }
        }

        Self {
            cp,
            reserved: cfg.reserved,
            type_names,
            fn_names,
            method_names,
            const_names,
            locals: HashMap::new(),
            local_aliases: HashMap::new(),
            reachable,
            loop_stack: Vec::new(),
            proxy_type_params: HashMap::new(),
            tp_subst: HashMap::new(),
            tmp_counter: 0,
            at: Cell::new(Span::new(FileId(0), 0, 0)),
            type_refused: Cell::new(false),
            refusals: RefCell::new(Vec::new()),
            writer: CodeWriter::new(cfg.indent_unit, 8192),
            fn_prefix: cfg.fn_prefix,
            method_prefix: cfg.method_prefix,
            const_prefix: cfg.const_prefix,
        }
    }

    pub fn line(&mut self, s: &str) {
        self.writer.line(s);
    }

    pub fn indent(&mut self) {
        self.writer.indent();
    }

    pub fn dedent(&mut self) {
        self.writer.dedent();
    }

    pub fn blank(&mut self) {
        self.writer.blank();
    }

    pub fn fresh_tmp(&mut self, prefix: &str) -> String {
        let n = self.tmp_counter;
        self.tmp_counter += 1;
        format!("{prefix}_{n}")
    }

    #[must_use]
    pub fn resolve_local_id(&self, mut id: LocalId) -> LocalId {
        let mut depth = 0_usize;
        while depth < 16 {
            depth += 1;
            if let Some(&next) = self.local_aliases.get(&id) {
                id = next;
            } else {
                break;
            }
        }
        id
    }

    pub fn local_name(&mut self, var: &VarDeclHir) -> String {
        let id = self.resolve_local_id(var.id);
        if let Some(existing) = self.locals.get(&id) {
            return existing.clone();
        }
        let clean = format!("{}_{}", sanitize_ident(&var.name, self.reserved), id.0);
        self.locals.insert(id, clean.clone());
        clean
    }

    #[must_use]
    pub fn lookup_local(&self, id: LocalId, fallback: &str) -> String {
        let resolved = self.resolve_local_id(id);
        self.locals.get(&resolved).cloned().unwrap_or_else(|| {
            format!("{}_{}", sanitize_ident(fallback, self.reserved), resolved.0)
        })
    }

    #[must_use]
    pub fn ty_name(&self, id: DefId) -> String {
        self.type_names
            .get(&id)
            .cloned()
            .unwrap_or_else(|| format!("DafnyType_{}", id.0))
    }

    #[must_use]
    pub fn fn_name(&self, id: DefId) -> String {
        self.fn_names
            .get(&id)
            .cloned()
            .unwrap_or_else(|| format!("{}{}", self.fn_prefix, id.0))
    }

    #[must_use]
    pub fn method_name(&self, id: DefId) -> String {
        self.method_names
            .get(&id)
            .cloned()
            .unwrap_or_else(|| format!("{}{}", self.method_prefix, id.0))
    }

    #[must_use]
    pub fn const_name(&self, id: DefId) -> String {
        self.const_names
            .get(&id)
            .cloned()
            .unwrap_or_else(|| format!("{}{}", self.const_prefix, id.0))
    }

    /// Records a construct that Dafny refuses. The generator continues, because Dafny can find another
    /// error first.
    pub fn refuse(&self, pass: Pass, at: Span, message: String) {
        self.refusals
            .borrow_mut()
            .push(Refusal { pass, at, message });
    }

    /// Starts a declaration.
    pub fn enter(&self, at: Span) {
        self.at.set(at);
        self.type_refused.set(false);
    }

    #[must_use]
    pub fn is_const_emitted(&self, c: &ConstHir) -> bool {
        const_is_compiled(c)
            && (self.cp.is_always_emitted(c.id, c.is_included) || self.reachable.contains(&c.id))
    }

    #[must_use]
    pub fn is_fn_emitted(&self, f: &FunctionHir) -> bool {
        func_is_compiled(f)
            && (self.cp.is_always_emitted(f.id, f.is_included) || self.reachable.contains(&f.id))
    }

    #[must_use]
    pub fn is_method_emitted(&self, m: &MethodHir) -> bool {
        method_is_compiled(m)
            && (self.cp.is_always_emitted(m.id, m.is_included) || self.reachable.contains(&m.id))
    }

    pub fn register_pattern_aliases(&mut self, pat: &TypedPattern) {
        collect_or_aliases(pat, &mut self.local_aliases);
    }

    /// Resolve the frame that a `break` leaves. Only a labelled `break` can leave a non-loop block.
    pub fn resolve_break_target(
        &mut self,
        label: Option<&str>,
        count: usize,
    ) -> Option<&LoopFrame> {
        self.resolve_exit_target(label, count, false)
    }

    /// Resolve the loop that a `continue` resumes.
    pub fn resolve_continue_target(
        &mut self,
        label: Option<&str>,
        count: usize,
    ) -> Option<&LoopFrame> {
        self.resolve_exit_target(label, count, true)
    }

    fn resolve_exit_target(
        &mut self,
        label: Option<&str>,
        count: usize,
        is_continue: bool,
    ) -> Option<&LoopFrame> {
        let mut frames = self.loop_stack.iter_mut().rev();
        let frame = match label {
            Some(lbl) => frames.find(|frame| {
                frame.dafny_label.as_deref() == Some(lbl) && (frame.is_loop || !is_continue)
            }),
            None => frames
                .filter(|frame| frame.is_loop)
                .nth(count.saturating_sub(1)),
        }?;
        frame.is_targeted = true;
        Some(frame)
    }

    /// Whether an unlabelled `break` or `continue` of the target language reaches the innermost
    /// Dafny loop, with no labelled block between them.
    #[must_use]
    pub fn innermost_frame_is_loop(&self) -> bool {
        self.loop_stack.last().is_some_and(|frame| frame.is_loop)
    }
}

/// A real literal without separators and exponent: `1.5e2` is `150.0`.
#[must_use]
pub fn decimal_digits(literal: &str) -> String {
    let literal = literal.replace('_', "");
    let Some((mantissa, exponent)) = literal.split_once(['e', 'E']) else {
        return literal;
    };
    let Ok(exponent) = exponent.parse::<i64>() else {
        return literal;
    };
    let (whole, fraction) = mantissa.split_once('.').unwrap_or((mantissa, ""));
    let digits = format!("{whole}{fraction}");
    let zeros = |n: i64| "0".repeat(usize::try_from(n).unwrap_or(0));
    let digit_count = i64::try_from(digits.len()).unwrap_or(i64::MAX);
    let point = i64::try_from(whole.len())
        .unwrap_or(i64::MAX)
        .saturating_add(exponent);
    if point <= 0 {
        return format!("0.{}{digits}", zeros(-point));
    }
    let digits = format!("{digits}{}", zeros(point - digit_count));
    let (whole, fraction) = digits.split_at(usize::try_from(point).unwrap_or(digits.len()));
    let fraction = if fraction.is_empty() { "0" } else { fraction };
    format!("{whole}.{fraction}")
}

/// Produce a collision-free identifier in `used`, keeping `sanitize_ident(raw, reserved)` when free.
pub fn unique_name<S: std::hash::BuildHasher>(
    used: &mut HashSet<String, S>,
    raw: &str,
    id: DefId,
    reserved: &[&str],
) -> String {
    unique_raw_ident(used, &sanitize_ident(raw, reserved), id)
}

fn unique_raw_ident<S: std::hash::BuildHasher>(
    used: &mut HashSet<String, S>,
    exact: &str,
    id: DefId,
) -> String {
    if used.insert(exact.to_owned()) {
        return exact.to_owned();
    }
    let mut candidate = format!("{exact}_{}", id.0);
    let mut extra = 0_usize;
    while !used.insert(candidate.clone()) {
        extra += 1;
        candidate = format!("{exact}_{}_{extra}", id.0);
    }
    candidate
}

fn collect_type_names(
    cp: &CompiledProgram<'_>,
    reserved: &[&str],
    top_used: &mut HashSet<String>,
) -> HashMap<DefId, String> {
    let program = cp.program;
    let datatypes = program.datatypes.iter();
    let classes = program.classes.iter();
    let traits = program.traits.iter();
    let newtypes = program.newtypes.iter();
    datatypes
        .map(|d| (d.id, &d.module_path, &d.name))
        .chain(classes.map(|c| (c.id, &c.module_path, &c.name)))
        .chain(traits.map(|t| (t.id, &t.module_path, &t.name)))
        .chain(newtypes.map(|n| (n.id, &n.module_path, &n.name)))
        .map(|(id, module_path, name)| {
            let full = qual_type_name(module_path, name);
            (id, unique_name(top_used, &full, id, reserved))
        })
        .collect()
}

fn collect_const_names(
    cp: &CompiledProgram<'_>,
    type_names: &HashMap<DefId, String>,
    reserved: &[&str],
    top_used: &mut HashSet<String>,
) -> HashMap<DefId, String> {
    let mut const_names = HashMap::new();
    for pass_included in [false, true] {
        for c in &cp.program.consts {
            if c.is_included != pass_included {
                continue;
            }
            let base = c.enclosing_type.map_or_else(
                || qual_type_name(&c.module_path, &c.name),
                |owner| {
                    type_names.get(&owner).map_or_else(
                        || qual_type_name(&c.module_path, &c.name),
                        |oname| format!("{oname}.{}", c.name),
                    )
                },
            );
            const_names.insert(c.id, unique_name(top_used, &base, c.id, reserved));
        }
    }
    const_names
}

/// `Owner_name` for members that the target emits at top level, `None` for in-type members.
fn hoisted_member_name(
    cp: &CompiledProgram<'_>,
    type_names: &HashMap<DefId, String>,
    cfg: NamingConfig,
    owner: DefId,
    name: &str,
    is_static: bool,
) -> Option<String> {
    let hoist = (cp.datatypes.contains_key(&owner) && cfg.top_level_datatype_members)
        || (is_static && cfg.top_level_static_members);
    hoist.then(|| {
        let oname = type_names.get(&owner).map_or("Owner", String::as_str);
        format!("{oname}_{name}")
    })
}

fn collect_fn_names(
    cp: &CompiledProgram<'_>,
    type_names: &HashMap<DefId, String>,
    cfg: NamingConfig,
    top_used: &mut HashSet<String>,
    member_used: &mut HashMap<DefId, HashSet<String>>,
) -> HashMap<DefId, String> {
    let mut fn_names = HashMap::new();
    for pass_included in [false, true] {
        for f in &cp.program.functions {
            if f.is_included != pass_included {
                continue;
            }
            let name = match f.enclosing_datatype {
                Some(owner) => {
                    hoisted_member_name(cp, type_names, cfg, owner, &f.name, f.is_static)
                        .map_or_else(
                            || {
                                let used = member_used.entry(owner).or_default();
                                unique_name(used, &f.name, f.id, cfg.reserved)
                            },
                            |qual| unique_name(top_used, &qual, f.id, cfg.reserved),
                        )
                }
                None => unique_name(top_used, &f.full_name, f.id, cfg.reserved),
            };
            fn_names.insert(f.id, name);
        }
    }
    fn_names
}

fn collect_method_names(
    cp: &CompiledProgram<'_>,
    type_names: &HashMap<DefId, String>,
    cfg: NamingConfig,
    top_used: &mut HashSet<String>,
    member_used: &mut HashMap<DefId, HashSet<String>>,
) -> HashMap<DefId, String> {
    let mut method_names = HashMap::new();
    if let Some(main_m) = cp.main_method {
        method_names.insert(
            main_m.id,
            unique_raw_ident(top_used, cfg.main_name, main_m.id),
        );
    }
    for pass_included in [false, true] {
        for m in &cp.program.methods {
            if m.is_included != pass_included || method_names.contains_key(&m.id) {
                continue;
            }
            let name = match m.enclosing_datatype {
                Some(owner) => {
                    hoisted_member_name(cp, type_names, cfg, owner, &m.name, m.is_static)
                        .map_or_else(
                            || {
                                let used = member_used.entry(owner).or_default();
                                unique_name(used, &m.name, m.id, cfg.reserved)
                            },
                            |qual| unique_name(top_used, &qual, m.id, cfg.reserved),
                        )
                }
                None if m.full_name == "Main" => unique_raw_ident(top_used, cfg.main_name, m.id),
                None => unique_name(top_used, &m.full_name, m.id, cfg.reserved),
            };
            method_names.insert(m.id, name);
        }
    }
    method_names
}

/// Ghost check that also treats calls to ghost methods and labeled ghost statements as ghost.
#[must_use]
pub fn is_ghost_stmt_in(cp: &CompiledProgram<'_>, stmt: &TypedStmt) -> bool {
    match &stmt.kind {
        TypedStmtKind::Assert { .. }
        | TypedStmtKind::Assume { .. }
        | TypedStmtKind::AssumeWf { .. }
        | TypedStmtKind::Reveal { .. }
        | TypedStmtKind::ConstructorDivider
        | TypedStmtKind::Modify { .. }
        | TypedStmtKind::Hide { .. }
        | TypedStmtKind::Calc { .. }
        | TypedStmtKind::Opaque { .. } => true,
        TypedStmtKind::Forall { body, .. } => body
            .as_deref()
            .is_none_or(|b| b.iter().all(|s| is_ghost_stmt_in(cp, s))),
        TypedStmtKind::MethodCall { method, .. } => {
            cp.methods.get(method).is_some_and(|m| m.is_ghost)
        }
        TypedStmtKind::VarDecl { vars, .. } => vars.iter().all(|v| v.is_ghost),
        TypedStmtKind::Block(stmts) => stmts.iter().all(|s| is_ghost_stmt_in(cp, s)),
        TypedStmtKind::Label { stmt: inner, .. } => is_ghost_stmt_in(cp, inner),
        _ => false,
    }
}

pub use bayleaf_resolve::model::floats::{fp_lit_bits32, fp_lit_bits64};

/// Exact IEEE-754 `f32` bits for a named `fp32.*` constant.
#[must_use]
pub const fn fp_const_bits32(c: bayleaf_resolve::FpConst) -> u32 {
    c.bits32()
}

/// Exact IEEE-754 `f64` bits for a named `fp64.*` constant.
#[must_use]
pub const fn fp_const_bits64(c: bayleaf_resolve::FpConst) -> u64 {
    c.bits64()
}

/// If Dafny uses `e` again after a call instead of saving its value before the call.
///
/// This is so for a local variable, also when the call assigns that variable: in `i, a[i] := M();`
/// the index is the new value of `i`.
#[must_use]
pub fn is_stable_expr(e: &TypedExpr) -> bool {
    match &e.kind {
        TypedExprKind::Local(..)
        | TypedExprKind::This
        | TypedExprKind::BoolLit(_)
        | TypedExprKind::IntLit(_)
        | TypedExprKind::RealLit(_)
        | TypedExprKind::ApproxLit { .. }
        | TypedExprKind::FpConst(_, _)
        | TypedExprKind::CharLit(..)
        | TypedExprKind::StringLit(..)
        | TypedExprKind::Null
        | TypedExprKind::ConstRef(_, _, None, _) => true,
        TypedExprKind::ConstRef(_, _, Some(receiver), _)
        | TypedExprKind::ArrayLength { receiver, .. }
        | TypedExprKind::MapMember { receiver, .. }
        | TypedExprKind::RealFloor(receiver) => is_stable_expr(receiver),
        TypedExprKind::FpBuiltin(_, _, args) => args.iter().all(is_stable_expr),
        _ => false,
    }
}

/// Operands that operand `idx + 1` of a chain is compared with; operand 0 is the first one.
///
/// `a < b < c` compares neighbours, but `a !! b !! c` means that all the sets are pairwise disjoint.
#[must_use]
pub fn chain_lefts(op: BinOp, idx: usize) -> std::ops::Range<usize> {
    if op == BinOp::Disjoint {
        0..idx + 1
    } else {
        idx..idx + 1
    }
}

/// Zip declarations with their operands, dropping ghost declarations. When the counts differ,
/// `args` is taken to hold operands for the non-ghost declarations only.
fn zip_exec<'a, P, A>(
    decls: &'a [P],
    args: &'a [A],
    is_ghost: impl Fn(&P) -> bool,
) -> Vec<(&'a P, &'a A)> {
    if decls.len() == args.len() {
        decls
            .iter()
            .zip(args)
            .filter(|(d, _)| !is_ghost(d))
            .collect()
    } else {
        decls.iter().filter(|d| !is_ghost(d)).zip(args).collect()
    }
}

/// Zip datatype constructor parameters with argument expressions, then filter out ghost parameters.
#[must_use]
pub fn exec_ctor_args<'a>(
    ctor: &'a DatatypeCtorHir,
    args: &'a [TypedExpr],
) -> Vec<(&'a DatatypeFieldHir, &'a TypedExpr)> {
    zip_exec(&ctor.params, args, |p| p.is_ghost)
}

/// Zip datatype constructor parameters with pattern arguments, then filter out ghost parameters.
#[must_use]
pub fn exec_pattern_ctor_args<'a>(
    ctor: &'a DatatypeCtorHir,
    args: &'a [TypedPattern],
) -> Vec<(&'a DatatypeFieldHir, &'a TypedPattern)> {
    zip_exec(&ctor.params, args, |p| p.is_ghost)
}

/// Zip variable declarations with RHS assignees, then filter out ghost variables.
#[must_use]
pub fn exec_var_decl_inits<'a>(
    vars: &'a [VarDeclHir],
    rhss: &'a [TypedAssignRhs],
) -> Option<Vec<(&'a VarDeclHir, &'a TypedAssignRhs)>> {
    let arity_matches =
        vars.len() == rhss.len() || vars.iter().filter(|v| !v.is_ghost).count() == rhss.len();
    arity_matches.then(|| zip_exec(vars, rhss, |v| v.is_ghost))
}

/// Filter call arguments using parameter ghost flags (for functions, methods, and constructors).
#[must_use]
pub fn exec_call_args<'a>(
    params: Option<&'a [VarDeclHir]>,
    args: &'a [TypedExpr],
) -> Vec<&'a TypedExpr> {
    args.iter()
        .enumerate()
        .filter(|(idx, _)| params.is_none_or(|ps| ps.get(*idx).is_none_or(|p| !p.is_ghost)))
        .map(|(_, a)| a)
        .collect()
}

/// Filter method call output LHS slots using return parameter ghost flags.
#[must_use]
pub fn exec_method_outs<'a>(
    returns: Option<&'a [VarDeclHir]>,
    outs: &'a [TypedAssignLhs],
) -> Vec<&'a TypedAssignLhs> {
    outs.iter()
        .enumerate()
        .filter(|(idx, _)| returns.is_none_or(|rs| rs.get(*idx).is_none_or(|r| !r.is_ghost)))
        .map(|(_, l)| l)
        .collect()
}

/// Filter explicit `return` values using full method return declarations.
#[must_use]
pub fn exec_return_values<'a>(
    all_returns: &[VarDeclHir],
    values: &'a [TypedExpr],
) -> Vec<&'a TypedExpr> {
    if all_returns.len() == values.len() {
        values
            .iter()
            .zip(all_returns.iter())
            .filter(|(_, r)| !r.is_ghost)
            .map(|(v, _)| v)
            .collect()
    } else {
        values.iter().collect()
    }
}

/// Filter `let` expression bindings using variable ghost flags.
#[must_use]
pub fn exec_let_bindings<'a>(
    vars: &'a [VarDeclHir],
    rhs: &'a [TypedExpr],
) -> Vec<(&'a VarDeclHir, &'a TypedExpr)> {
    zip_exec(vars, rhs, |v| v.is_ghost)
}

/// Collect variable bindings inside a pattern (excluding ghost bindings).
pub fn collect_pattern_vars<'a>(pat: &'a TypedPattern, out: &mut Vec<&'a VarDeclHir>) {
    match pat {
        TypedPattern::Wildcard(_, _) | TypedPattern::Lit(_) => {}
        TypedPattern::Var(v) => {
            if !v.is_ghost {
                out.push(v);
            }
        }
        TypedPattern::Ctor { args, .. } => {
            for a in args {
                collect_pattern_vars(a, out);
            }
        }
        TypedPattern::Tuple { elems, .. } => {
            for e in elems {
                collect_pattern_vars(e, out);
            }
        }
        TypedPattern::Or { left, right, .. } => {
            collect_pattern_vars(left, out);
            collect_pattern_vars(right, out);
        }
    }
}

fn collect_or_aliases(pat: &TypedPattern, aliases: &mut HashMap<LocalId, LocalId>) {
    match pat {
        TypedPattern::Wildcard(_, _) | TypedPattern::Var(_) | TypedPattern::Lit(_) => {}
        TypedPattern::Ctor { args, .. } => {
            for a in args {
                collect_or_aliases(a, aliases);
            }
        }
        TypedPattern::Tuple { elems, .. } => {
            for e in elems {
                collect_or_aliases(e, aliases);
            }
        }
        TypedPattern::Or { left, right, .. } => {
            collect_or_aliases(left, aliases);
            collect_or_aliases(right, aliases);
            let mut left_vars = Vec::new();
            let mut right_vars = Vec::new();
            collect_pattern_vars(left, &mut left_vars);
            collect_pattern_vars(right, &mut right_vars);
            let right_by_name: HashMap<&str, LocalId> =
                right_vars.iter().map(|v| (v.name.as_str(), v.id)).collect();
            for lv in left_vars {
                if let Some(&rid) = right_by_name.get(lv.name.as_str())
                    && lv.id != rid
                {
                    aliases.insert(lv.id, rid);
                }
            }
        }
    }
}

/// Merge bindings produced by left and right arms of an `Or` pattern into guarded expressions.
#[must_use]
pub fn merge_or_bindings<F>(
    left_cond: &str,
    left_binds: &[(String, String)],
    right_binds: &[(String, String)],
    mut make_ternary: F,
) -> Vec<(String, String)>
where
    F: FnMut(&str, &str, &str) -> String,
{
    let left_map: HashMap<&str, &str> = left_binds
        .iter()
        .map(|(n, e)| (n.as_str(), e.as_str()))
        .collect();
    right_binds
        .iter()
        .map(|(name, r_expr)| {
            let expr = match left_map.get(name.as_str()) {
                Some(&l_expr) if l_expr != r_expr => make_ternary(left_cond, l_expr, r_expr),
                _ => r_expr.clone(),
            };
            (name.clone(), expr)
        })
        .collect()
}

/// Compute all `DefId`s reachable from non-included compiled declarations so referenced
/// `is_included` items are included in single-file emission while unreferenced library items
/// are skipped.
#[must_use]
pub fn compute_reachable_included(cp: &CompiledProgram<'_>) -> HashSet<DefId> {
    let mut visited = HashSet::new();
    let mut queue = VecDeque::new();

    for c in &cp.program.consts {
        if cp.is_always_emitted(c.id, c.is_included) && const_is_compiled(c) {
            queue.push_back(c.id);
        }
    }
    for f in &cp.program.functions {
        if cp.is_always_emitted(f.id, f.is_included) && func_is_compiled(f) {
            queue.push_back(f.id);
        }
    }
    for m in &cp.program.methods {
        if cp.is_always_emitted(m.id, m.is_included) && method_is_compiled(m) {
            queue.push_back(m.id);
        }
    }
    if let Some(main_m) = cp.main_method {
        queue.push_back(main_m.id);
    }
    for tm in &cp.test_methods {
        queue.push_back(tm.id);
    }

    // Types are emitted without a reachability check, so the code that belongs to a type (iterator
    // bodies, instance constants, witnesses and constraints) is always a root.
    for cls in &cp.program.classes {
        if let Some(body) = &cls.iterator_body {
            collect_stmt_slice_refs(body, &mut queue);
        }
    }
    for c in &cp.program.consts {
        if c.enclosing_type.is_some() && !c.is_static && const_is_compiled(c) {
            queue.push_back(c.id);
        }
    }
    for sub in &cp.program.subsets {
        collect_expr_refs(&sub.constraint, &mut queue);
        if let TypedWitness::Expr(w) = &sub.witness {
            collect_expr_refs(w, &mut queue);
        }
    }
    for nt in &cp.program.newtypes {
        if let Some(constraint) = &nt.constraint {
            collect_expr_refs(constraint, &mut queue);
        }
        if let TypedWitness::Expr(w) = &nt.witness {
            collect_expr_refs(w, &mut queue);
        }
    }
    while let Some(id) = queue.pop_front() {
        if visited.insert(id) {
            collect_def_refs(cp, id, &mut queue);
        }
    }

    visited
}

/// Collects the declarations that the code of `id` can use, including the overrides that a call to
/// a trait member can dispatch to.
pub(crate) fn collect_def_refs(cp: &CompiledProgram<'_>, id: DefId, out: &mut VecDeque<DefId>) {
    if let Some(c) = cp.consts.get(&id)
        && let Some(init) = &c.init
    {
        collect_expr_refs(init, out);
    }
    if let Some(f) = cp.functions.get(&id) {
        if let Some(body) = &f.body {
            collect_expr_refs(body, out);
        }
        if let Some(stmts) = &f.by_method {
            collect_stmt_slice_refs(stmts, out);
        }
    }
    if let Some(m) = cp.methods.get(&id)
        && let Some(body) = &m.body
    {
        collect_stmt_slice_refs(body, out);
    }
    if let Some(overrides) = cp.overrides.get(&id) {
        out.extend(overrides);
    }
}

fn collect_stmt_refs(stmt: &TypedStmt, out: &mut VecDeque<DefId>) {
    match &stmt.kind {
        TypedStmtKind::Block(stmts) => collect_stmt_slice_refs(stmts, out),
        TypedStmtKind::VarDecl { init, .. } => collect_var_init_refs(init.as_ref(), out),
        TypedStmtKind::Assign { lhs, rhs } => {
            for l in lhs {
                collect_lhs_refs(l, out);
            }
            for r in rhs {
                if let TypedAssignRhs::Expr(e) = r {
                    collect_expr_refs(e, out);
                }
            }
        }
        TypedStmtKind::AssignSuchThat { lhs, predicate } => {
            for l in lhs {
                collect_lhs_refs(l, out);
            }
            collect_expr_refs(predicate, out);
        }
        TypedStmtKind::MethodCall {
            method,
            receiver,
            args,
            outs,
            ..
        } => {
            out.push_back(*method);
            if let Some(r) = receiver {
                collect_expr_refs(r, out);
            }
            collect_expr_slice_refs(args, out);
            for l in outs {
                collect_lhs_refs(l, out);
            }
        }
        TypedStmtKind::ExprStmt(e) | TypedStmtKind::Assume { expr: e, .. } => {
            collect_expr_refs(e, out);
        }
        TypedStmtKind::Expect { expr, msg } => {
            collect_expr_refs(expr, out);
            if let Some(m) = msg {
                collect_expr_refs(m, out);
            }
        }
        TypedStmtKind::If { .. }
        | TypedStmtKind::IfCase { .. }
        | TypedStmtKind::While { .. }
        | TypedStmtKind::For { .. }
        | TypedStmtKind::Match { .. } => collect_control_stmt_refs(stmt, out),
        TypedStmtKind::Return { values }
        | TypedStmtKind::Print(values)
        | TypedStmtKind::Yield(values) => {
            collect_expr_slice_refs(values, out);
        }
        TypedStmtKind::Label { stmt: inner, .. } => collect_stmt_refs(inner, out),
        TypedStmtKind::Forall { range, body, .. } => {
            if let Some(r) = range {
                collect_expr_refs(r, out);
            }
            if let Some(b) = body {
                collect_stmt_slice_refs(b, out);
            }
        }
        TypedStmtKind::Assert { .. }
        | TypedStmtKind::AssumeWf { .. }
        | TypedStmtKind::Reveal { .. }
        | TypedStmtKind::ConstructorDivider
        | TypedStmtKind::Modify { .. }
        | TypedStmtKind::Hide { .. }
        | TypedStmtKind::Calc { .. }
        | TypedStmtKind::Break { .. }
        | TypedStmtKind::Continue { .. }
        | TypedStmtKind::Opaque { .. } => {}
    }
}

fn collect_stmt_slice_refs(stmts: &[TypedStmt], out: &mut VecDeque<DefId>) {
    for s in stmts {
        collect_stmt_refs(s, out);
    }
}

fn collect_expr_slice_refs(exprs: &[TypedExpr], out: &mut VecDeque<DefId>) {
    for e in exprs {
        collect_expr_refs(e, out);
    }
}

fn collect_var_init_refs(init: Option<&TypedVarInit>, out: &mut VecDeque<DefId>) {
    match init {
        Some(TypedVarInit::Assign(rhss)) => {
            for r in rhss {
                if let TypedAssignRhs::Expr(e) = r {
                    collect_expr_refs(e, out);
                }
            }
        }
        Some(TypedVarInit::SuchThat { predicate, .. }) => collect_expr_refs(predicate, out),
        None => {}
    }
}

fn collect_control_stmt_refs(stmt: &TypedStmt, out: &mut VecDeque<DefId>) {
    match &stmt.kind {
        TypedStmtKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            if let Some(c) = cond {
                collect_expr_refs(c, out);
            }
            collect_stmt_slice_refs(then_branch, out);
            if let Some(el) = else_branch {
                collect_stmt_refs(el, out);
            }
        }
        TypedStmtKind::IfCase { cases } => {
            for (g, body, _) in cases {
                collect_expr_refs(g, out);
                collect_stmt_slice_refs(body, out);
            }
        }
        TypedStmtKind::While { cond, body, .. } => {
            if let Some(c) = cond {
                collect_expr_refs(c, out);
            }
            if let Some(b) = body {
                collect_stmt_slice_refs(b, out);
            }
        }
        TypedStmtKind::For {
            start, end, body, ..
        } => {
            collect_expr_refs(start, out);
            if let Some(e) = end {
                collect_expr_refs(e, out);
            }
            if let Some(b) = body {
                collect_stmt_slice_refs(b, out);
            }
        }
        TypedStmtKind::Match { scrutinee, cases } => {
            collect_expr_refs(scrutinee, out);
            for c in cases {
                collect_pattern_refs(&c.pattern, out);
                collect_stmt_slice_refs(&c.body, out);
            }
        }
        _ => {}
    }
}

fn collect_lhs_refs(lhs: &TypedAssignLhs, out: &mut VecDeque<DefId>) {
    match lhs {
        TypedAssignLhs::Local(..) => {}
        TypedAssignLhs::Field { receiver, .. } => collect_expr_refs(receiver, out),
        TypedAssignLhs::Index {
            receiver, indices, ..
        } => {
            collect_expr_refs(receiver, out);
            collect_expr_slice_refs(indices, out);
        }
    }
}

fn collect_pattern_refs(pat: &TypedPattern, out: &mut VecDeque<DefId>) {
    match pat {
        TypedPattern::Wildcard(_, _) | TypedPattern::Var(_) => {}
        TypedPattern::Lit(e) => collect_expr_refs(e, out),
        TypedPattern::Ctor { args, .. } => {
            for a in args {
                collect_pattern_refs(a, out);
            }
        }
        TypedPattern::Tuple { elems, .. } => {
            for e in elems {
                collect_pattern_refs(e, out);
            }
        }
        TypedPattern::Or { left, right, .. } => {
            collect_pattern_refs(left, out);
            collect_pattern_refs(right, out);
        }
    }
}

pub(crate) fn collect_expr_refs(expr: &TypedExpr, out: &mut VecDeque<DefId>) {
    match &expr.kind {
        TypedExprKind::ConstRef(id, _, r, _) => {
            out.push_back(*id);
            if let Some(rec) = r {
                collect_expr_refs(rec, out);
            }
        }
        TypedExprKind::PrefixEq { k, left, right, .. } => {
            collect_expr_refs(k, out);
            collect_expr_refs(left, out);
            collect_expr_refs(right, out);
        }
        TypedExprKind::FunctionCall {
            func,
            receiver,
            args,
            ..
        } => {
            out.push_back(*func);
            if let Some(r) = receiver {
                collect_expr_refs(r, out);
            }
            collect_expr_slice_refs(args, out);
        }
        TypedExprKind::NewObject { ctor_id, args, .. } => {
            if let Some(cid) = ctor_id {
                out.push_back(*cid);
            }
            collect_expr_slice_refs(args, out);
        }
        TypedExprKind::Tuple(xs)
        | TypedExprKind::SeqDisplay(xs)
        | TypedExprKind::SetDisplay { elems: xs, .. }
        | TypedExprKind::MultiSetDisplay(xs)
        | TypedExprKind::DatatypeCtor { args: xs, .. }
        | TypedExprKind::Unchanged { exprs: xs, .. } => collect_expr_slice_refs(xs, out),
        TypedExprKind::TupleIndex { receiver: x, .. }
        | TypedExprKind::MultiSetFrom(x)
        | TypedExprKind::Cardinality(x)
        | TypedExprKind::Unary { expr: x, .. }
        | TypedExprKind::Cast { expr: x, .. }
        | TypedExprKind::IsType { expr: x, .. }
        | TypedExprKind::DatatypeDiscriminator { receiver: x, .. }
        | TypedExprKind::DatatypeDestructor { receiver: x, .. }
        | TypedExprKind::MapMember { receiver: x, .. }
        | TypedExprKind::RealFloor(x)
        | TypedExprKind::FieldRead { receiver: x, .. }
        | TypedExprKind::ArrayLength { receiver: x, .. }
        | TypedExprKind::Old { expr: x, .. }
        | TypedExprKind::Fresh { expr: x, .. }
        | TypedExprKind::Allocated(x)
        | TypedExprKind::Assigned(x) => collect_expr_refs(x, out),
        TypedExprKind::SeqComprehension { len: a, init: b }
        | TypedExprKind::Binary {
            left: a, right: b, ..
        } => {
            collect_expr_refs(a, out);
            collect_expr_refs(b, out);
        }
        TypedExprKind::MapDisplay { .. }
        | TypedExprKind::ChainedRel { .. }
        | TypedExprKind::DatatypeUpdate { .. }
        | TypedExprKind::Apply { .. }
        | TypedExprKind::ArrowRequires { .. }
        | TypedExprKind::ArrowReads { .. }
        | TypedExprKind::Index { .. }
        | TypedExprKind::IndexUpdate { .. }
        | TypedExprKind::Slice { .. }
        | TypedExprKind::If { .. }
        | TypedExprKind::Let { .. }
        | TypedExprKind::Match { .. }
        | TypedExprKind::Lambda { .. }
        | TypedExprKind::StmtExpr { .. }
        | TypedExprKind::NewArray { .. }
        | TypedExprKind::SetComprehension { .. }
        | TypedExprKind::Quantifier { .. }
        | TypedExprKind::FpBuiltin(_, _, _)
        | TypedExprKind::MemLoc { .. } => collect_misc_expr_refs(expr, out),
        TypedExprKind::BoolLit(_)
        | TypedExprKind::IntLit(_)
        | TypedExprKind::RealLit(_)
        | TypedExprKind::ApproxLit { .. }
        | TypedExprKind::FpConst(_, _)
        | TypedExprKind::CharLit(_, _)
        | TypedExprKind::StringLit(_, _)
        | TypedExprKind::Local(_, _)
        | TypedExprKind::This
        | TypedExprKind::Null
        | TypedExprKind::Unreachable
        | TypedExprKind::Error => {}
    }
}

fn collect_misc_expr_refs(expr: &TypedExpr, out: &mut VecDeque<DefId>) {
    match &expr.kind {
        TypedExprKind::MapDisplay { entries, .. } => {
            for (k, v) in entries {
                collect_expr_refs(k, out);
                collect_expr_refs(v, out);
            }
        }
        TypedExprKind::FpBuiltin(_, _, args) => {
            for a in args {
                collect_expr_refs(a, out);
            }
        }
        TypedExprKind::ChainedRel { first, ops } => {
            collect_expr_refs(first, out);
            for (_, rhs) in ops {
                collect_expr_refs(rhs, out);
            }
        }
        TypedExprKind::DatatypeUpdate {
            receiver, updates, ..
        } => {
            collect_expr_refs(receiver, out);
            for (_, v) in updates {
                collect_expr_refs(v, out);
            }
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args } => {
            collect_expr_refs(callee, out);
            collect_expr_slice_refs(args, out);
        }
        TypedExprKind::Index { receiver, indices } => {
            collect_expr_refs(receiver, out);
            collect_expr_slice_refs(indices, out);
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            collect_expr_refs(receiver, out);
            collect_expr_refs(index, out);
            collect_expr_refs(value, out);
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            collect_expr_refs(receiver, out);
            if let Some(s) = start {
                collect_expr_refs(s, out);
            }
            if let Some(e) = end {
                collect_expr_refs(e, out);
            }
        }
        TypedExprKind::If { .. }
        | TypedExprKind::Let { .. }
        | TypedExprKind::Match { .. }
        | TypedExprKind::Lambda { .. }
        | TypedExprKind::StmtExpr { .. }
        | TypedExprKind::NewArray { .. }
        | TypedExprKind::SetComprehension { .. }
        | TypedExprKind::Quantifier { .. }
        | TypedExprKind::MemLoc { .. } => collect_tail_expr_refs(expr, out),
        _ => {}
    }
}

fn collect_tail_expr_refs(expr: &TypedExpr, out: &mut VecDeque<DefId>) {
    match &expr.kind {
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_expr_refs(cond, out);
            collect_expr_refs(then_branch, out);
            collect_expr_refs(else_branch, out);
        }
        TypedExprKind::Let { rhs, body, .. } => {
            collect_expr_slice_refs(rhs, out);
            collect_expr_refs(body, out);
        }
        TypedExprKind::Match { scrutinee, cases } => {
            collect_expr_refs(scrutinee, out);
            for c in cases {
                collect_pattern_refs(&c.pattern, out);
                collect_expr_refs(&c.body, out);
            }
        }
        TypedExprKind::Lambda { body, .. } => collect_expr_refs(body, out),
        TypedExprKind::StmtExpr { stmt, expr } => {
            collect_stmt_refs(stmt, out);
            collect_expr_refs(expr, out);
        }
        TypedExprKind::NewArray { dims, init, .. } => {
            collect_expr_slice_refs(dims, out);
            if let Some(i) = init {
                collect_expr_refs(i, out);
            }
        }
        TypedExprKind::SetComprehension {
            range,
            term,
            map_val,
            ..
        } => {
            if let Some(r) = range {
                collect_expr_refs(r, out);
            }
            if let Some(t) = term {
                collect_expr_refs(t, out);
            }
            if let Some(m) = map_val {
                collect_expr_refs(m, out);
            }
        }
        TypedExprKind::Quantifier { range, body, .. } => {
            if let Some(r) = range {
                collect_expr_refs(r, out);
            }
            collect_expr_refs(body, out);
        }
        TypedExprKind::MemLoc {
            receiver, indices, ..
        } => {
            if let Some(r) = receiver {
                collect_expr_refs(r, out);
            }
            collect_expr_slice_refs(indices, out);
        }
        _ => {}
    }
}

fn collect_exec_stmt_refs(cp: &CompiledProgram<'_>, stmt: &TypedStmt, out: &mut VecDeque<DefId>) {
    if is_ghost_stmt_in(cp, stmt) {
        return;
    }
    match &stmt.kind {
        TypedStmtKind::Block(stmts) => {
            for s in stmts {
                collect_exec_stmt_refs(cp, s, out);
            }
        }
        TypedStmtKind::Label { stmt: inner, .. } => collect_exec_stmt_refs(cp, inner, out),
        _ => collect_stmt_refs(stmt, out),
    }
}

#[must_use]
pub fn compute_abstract_bodyless_callers(cp: &CompiledProgram<'_>) -> HashSet<DefId> {
    let mut dead: HashSet<DefId> = HashSet::new();
    for f in &cp.program.functions {
        if !f.is_ghost
            && !func_is_compiled(f)
            && !f
                .enclosing_datatype
                .is_some_and(|oid| cp.traits.contains_key(&oid))
        {
            dead.insert(f.id);
        }
    }
    for m in &cp.program.methods {
        if !m.is_ghost
            && !method_is_compiled(m)
            && !m.enclosing_datatype.is_some_and(|oid| {
                cp.traits.contains_key(&oid) || cp.classes.get(&oid).is_some_and(|c| c.is_iterator)
            })
        {
            dead.insert(m.id);
        }
    }
    // The code of a replaced module is that of its replacement.
    dead.retain(|id| !cp.program.replaced_defs.contains_key(id));
    if dead.is_empty() {
        return dead;
    }
    let mut changed = true;
    while changed {
        changed = false;
        let mut refs = VecDeque::new();
        for f in &cp.program.functions {
            if !func_is_compiled(f) || dead.contains(&f.id) {
                continue;
            }
            refs.clear();
            if let Some(stmts) = &f.by_method {
                for s in stmts {
                    collect_exec_stmt_refs(cp, s, &mut refs);
                }
            } else if let Some(body) = &f.body {
                collect_expr_refs(body, &mut refs);
            }
            if refs.iter().any(|id| dead.contains(id)) {
                dead.insert(f.id);
                changed = true;
            }
        }
        for m in &cp.program.methods {
            if !method_is_compiled(m) || dead.contains(&m.id) {
                continue;
            }
            refs.clear();
            if let Some(stmts) = &m.body {
                for s in stmts {
                    collect_exec_stmt_refs(cp, s, &mut refs);
                }
            }
            if refs.iter().any(|id| dead.contains(id)) {
                dead.insert(m.id);
                changed = true;
            }
        }
        for c in &cp.program.consts {
            if !const_is_compiled(c) || dead.contains(&c.id) {
                continue;
            }
            refs.clear();
            if let Some(init) = &c.init {
                collect_expr_refs(init, &mut refs);
            }
            if refs.iter().any(|id| dead.contains(id)) {
                dead.insert(c.id);
                changed = true;
            }
        }
    }
    dead
}
