use crate::common::PY_RESERVED;
use crate::dast::{escape_string_lit, sanitize_ident};

pub fn py_ident(raw: &str) -> String {
    let s = sanitize_ident(raw, PY_RESERVED);
    if s.starts_with("__") {
        format!("d_{s}")
    } else {
        s
    }
}

pub fn clean_py_int_lit(s: &str) -> String {
    if s.starts_with("0x") || s.starts_with("0X") {
        return s.replace('_', "");
    }
    let clean = s.replace('_', "");
    let stripped = clean.trim_start_matches('0');
    if stripped.is_empty() {
        "0".to_owned()
    } else {
        stripped.to_owned()
    }
}

pub fn py_string_lit(s: &str, raw_units: Option<&[u16]>) -> String {
    raw_units.map_or_else(
        || format!("\"{}\"", escape_string_lit(s, false)),
        |units| {
            let mut out = String::from("\"");
            for &u in units {
                match u {
                    0x00 => out.push_str("\\0"),
                    0x09 => out.push_str("\\t"),
                    0x0A => out.push_str("\\n"),
                    0x0D => out.push_str("\\r"),
                    0x22 => out.push_str("\\\""),
                    0x5C => out.push_str("\\\\"),
                    0x20..=0x7E => {
                        if let Some(ch) = char::from_u32(u32::from(u)) {
                            out.push(ch);
                        }
                    }
                    _ => {
                        use std::fmt::Write as _;
                        let _ = write!(out, "\\u{u:04x}");
                    }
                }
            }
            out.push('"');
            out
        },
    )
}

pub const PY_PRELUDE: &str = r#"import math
import sys
from itertools import islice as _dafny_islice

_dafny_optimize_wrappers = True
_dafny_unicode_char = True
_ITER_DONE = object()

class _PyBreak(Exception):
    def __init__(self, target):
        self.target = target

class _PyContinue(Exception):
    def __init__(self, target):
        self.target = target

class _DafnyArray(list):
    def __eq__(self, other):
        return self is other
    def __ne__(self, other):
        return self is not other
    __hash__ = object.__hash__

def _dafny_new_array(arr, dims=None):
    if isinstance(arr, str):
        arr = [_DafnyChar(c) for c in arr]
    a = _DafnyArray(arr)
    if dims is not None:
        a._dims = tuple(dims)
    return a

def _dafny_array_len(a, dim):
    if hasattr(a, "_dims") and dim < len(a._dims):
        return a._dims[dim]
    return len(a)

class _DafnyTuple(tuple):
    pass

def _dafny_tuple(*args):
    return _DafnyTuple(args)

class _DafnyChar:
    __slots__ = ("val", "code")
    def __init__(self, v):
        if isinstance(v, _DafnyChar):
            self.val = v.val
            self.code = v.code
        elif isinstance(v, int):
            self.code = v
            self.val = chr(v)
        else:
            s = str(v)
            self.val = s
            self.code = ord(s[0]) if s else 0
    def __eq__(self, other):
        if isinstance(other, _DafnyChar):
            return self.code == other.code
        return False
    def __ne__(self, other):
        return not self.__eq__(other)
    def __lt__(self, other):
        return self.code < _dafny_char_code(other)
    def __le__(self, other):
        return self.code <= _dafny_char_code(other)
    def __gt__(self, other):
        return self.code > _dafny_char_code(other)
    def __ge__(self, other):
        return self.code >= _dafny_char_code(other)
    def __add__(self, other):
        return _DafnyChar(self.code + _dafny_char_code(other))
    def __sub__(self, other):
        return _DafnyChar(self.code - _dafny_char_code(other))
    def __hash__(self):
        return hash(("_dc", self.code))
    def __repr__(self):
        return "'" + _dafny_escape_char(self.val) + "'"

def _dafny_char(v):
    return v if isinstance(v, _DafnyChar) else _DafnyChar(v)

def _dafny_char_val(c):
    if isinstance(c, _DafnyChar):
        return c.val
    if isinstance(c, int):
        return chr(c)
    return str(c)

def _dafny_char_code(c):
    if isinstance(c, _DafnyChar):
        return c.code
    if isinstance(c, int):
        return c
    return ord(str(c)[0]) if c else 0

def _dafny_escape_char(c):
    if c == "\0": return "\\0"
    if c == "\t": return "\\t"
    if c == "\n": return "\\n"
    if c == "\r": return "\\r"
    if c == "\\": return "\\\\"
    if c == "\"": return "\\\""
    if c == "'": return "\\'"
    return c

def _dafny_escape_str(s):
    chars = s if isinstance(s, str) else "".join(_dafny_char_val(c) for c in s)
    return "\"" + "".join(_dafny_escape_char(c) for c in chars) + "\""

class _DafnyReal:
    __slots__ = ("num", "den")
    def __init__(self, num, den=1):
        if den < 0:
            num = -num
            den = -den
        self.num = num
        self.den = den
    def __add__(self, other): return _dafny_real_add(self, other)
    def __sub__(self, other): return _dafny_real_add(self, _DafnyReal(-other.num, other.den))
    def __mul__(self, other): return _DafnyReal(self.num * other.num, self.den * other.den)
    def __truediv__(self, other): return _DafnyReal(self.num * other.den, self.den * other.num)
    def __neg__(self): return _DafnyReal(-self.num, self.den)
    def __eq__(self, other):
        return isinstance(other, _DafnyReal) and self.num * other.den == other.num * self.den
    def __ne__(self, other): return not self.__eq__(other)
    def __lt__(self, other): return self.num * other.den < other.num * self.den
    def __le__(self, other): return self.num * other.den <= other.num * self.den
    def __gt__(self, other): return self.num * other.den > other.num * self.den
    def __ge__(self, other): return self.num * other.den >= other.num * self.den
    def floor(self):
        q = self.num // self.den
        return q
    def to_string(self):
        if self.num == 0:
            return "0.0"
        g = math.gcd(abs(self.num), self.den)
        num = self.num // g
        den = self.den // g
        if den == 1:
            return f"{num}.0"
        d, p2, p5 = den, 0, 0
        while d % 2 == 0:
            d //= 2
            p2 += 1
        while d % 5 == 0:
            d //= 5
            p5 += 1
        if d != 1:
            return f"({num}.0 / {den}.0)"
        k = max(p2, p5)
        scaled = num * (2 ** (k - p2)) * (5 ** (k - p5))
        neg = scaled < 0
        if neg:
            scaled = -scaled
        digits = str(scaled).rjust(k + 1, "0")
        cut = len(digits) - k
        return ("-" if neg else "") + digits[:cut] + "." + digits[cut:]

def _dafny_real(num, den=1):
    return _DafnyReal(num, den)

def _dafny_real_add(a, b):
    if a.den == b.den:
        return _DafnyReal(a.num + b.num, a.den)
    if b.den % a.den == 0:
        return _DafnyReal(a.num * (b.den // a.den) + b.num, b.den)
    if a.den % b.den == 0:
        return _DafnyReal(a.num + b.num * (a.den // b.den), a.den)
    return _DafnyReal(a.num * b.den + b.num * a.den, a.den * b.den)

def _dafny_real_from_str(s):
    s = s.replace("_", "")
    neg = s.startswith("-")
    if neg:
        s = s[1:]
    if "." in s:
        ip, fp = s.split(".", 1)
    else:
        ip, fp = s, ""
    fp = fp.rstrip("0")
    num = int((ip or "0") + fp)
    if neg and num != 0:
        num = -num
    return _DafnyReal(num, 10 ** len(fp))

def _dafny_f32(x):
    import struct
    try:
        return struct.unpack("f", struct.pack("f", float(x)))[0]
    except OverflowError:
        return float("inf") if x > 0 else float("-inf")

def _dafny_real_from_f64(v):
    import struct
    bits = struct.unpack(">Q", struct.pack(">d", float(v)))[0]
    neg = (bits >> 63) != 0
    exp_bits = (bits >> 52) & 0x7FF
    frac = bits & ((1 << 52) - 1)
    mant = frac if exp_bits == 0 else ((1 << 52) | frac)
    exp = -1074 if exp_bits == 0 else exp_bits - 1023 - 52
    if mant == 0:
        return _DafnyReal(0, 1)
    while (mant & 1) == 0 and exp < 0:
        mant >>= 1
        exp += 1
    signed = -mant if neg else mant
    return _DafnyReal(signed << exp, 1) if exp >= 0 else _DafnyReal(signed, 1 << (-exp))

def _dafny_rat_to_fp(num, den, prec, emax, min_sub):
    import math
    if num == 0:
        return 0.0
    neg = num < 0
    a = -num if neg else num
    b = -den if den < 0 else den
    e = a.bit_length() - b.bit_length()
    if not (a >= (b << e) if e >= 0 else (a << (-e)) >= b):
        e -= 1
    if e > emax:
        return float("-inf") if neg else float("inf")
    if e < min_sub - 1:
        return -0.0 if neg else 0.0
    shift = max(e - (prec - 1), min_sub)
    num_s = a if shift >= 0 else (a << (-shift))
    den_s = (b << shift) if shift >= 0 else b
    q, rem = divmod(num_s, den_s)
    twice = rem << 1
    if twice > den_s or (twice == den_s and (q & 1) == 1):
        q += 1
    mag = math.ldexp(float(q), shift)
    return -mag if neg else mag

def _dafny_real_to_f64(r):
    return _dafny_rat_to_fp(r.num, r.den, 53, 1023, -1074)

def _dafny_real_to_f32(r):
    return _dafny_f32(_dafny_rat_to_fp(r.num, r.den, 24, 127, -149))

class _DafnyLazy:
    __slots__ = ("_fn", "_memo", "_done")
    def __init__(self, fn):
        self._fn = fn
        self._memo = None
        self._done = False

def _dafny_lazy(fn):
    return _DafnyLazy(fn)

def _dafny_force(v):
    while isinstance(v, _DafnyLazy):
        if not v._done:
            v._memo = v._fn()
            v._done = True
        v = v._memo
    return v

# The hash codes are those of Dafny's runtime, because they give the order of the elements of a
# set. A character is an exception: its hash code in Dafny differs in each run.
def _dafny_hash(v):
    v = _dafny_force(v)
    if isinstance(v, _DafnyChar):
        return v.code
    if isinstance(v, _DafnyReal):
        from fractions import Fraction
        return hash(Fraction(v.num, v.den))
    if isinstance(v, str):
        return hash(tuple(ord(c) for c in v))
    if isinstance(v, (list, tuple)) and not isinstance(v, _DafnyArray):
        return hash(tuple(_DafnyKey(e) for e in v))
    if isinstance(v, _DafnySet):
        return hash(v._keys)
    if isinstance(v, _DafnyMap):
        return hash(frozenset(_DafnyKey(k) for k, _ in v._entries))
    if isinstance(v, _DafnyMultiSet):
        return hash(frozenset(_DafnyKey(k) for k, c in v._pairs if c > 0))
    if hasattr(v, "_dafny_dt"):
        # The fields of a codatatype can be infinite.
        if v._is_co:
            return 0
        if v._unwrapped and len(v._fields) == 1:
            return _dafny_hash(getattr(v, v._fields[0]))
        return hash(tuple(_DafnyKey(getattr(v, f)) for f in v._fields))
    return hash(v)

class _DafnyKey:
    __slots__ = ("val", "code")
    def __init__(self, val):
        self.val = val
        self.code = _dafny_hash(val)
    def __hash__(self):
        return self.code
    def __eq__(self, other):
        return _dafny_eq(self.val, other.val)

# A copy of a value of a subclass of frozenset is a new table, as in Dafny's runtime.
class _DafnyKeys(frozenset):
    __slots__ = ()

class _DafnySet:
    __slots__ = ("_keys",)
    def __init__(self, elems=()):
        self._keys = _DafnyKeys(_DafnyKey(e) for e in elems)
    @classmethod
    def _of(cls, keys):
        s = cls.__new__(cls)
        s._keys = _DafnyKeys(keys)
        return s
    # The value of a set display.
    @classmethod
    def display(cls, elems):
        return cls._of({_DafnyKey(e) for e in elems})
    # The value of a set comprehension.
    @classmethod
    def from_iter(cls, it):
        keys = _DafnyKeys()
        seen = set()
        small = True
        for e in it:
            key = _DafnyKey(e)
            if key not in seen:
                if small and len(seen) < 32:
                    keys = _DafnyKeys(frozenset.union(keys, keys, _DafnyKeys([key])))
                else:
                    small = False
                seen.add(key)
        return cls._of(keys if small else seen)
    def __len__(self):
        return len(self._keys)
    def __contains__(self, x):
        return _DafnyKey(x) in self._keys
    def __iter__(self):
        return (k.val for k in self._keys)
    def union(self, other):
        return _DafnySet._of(frozenset.union(self._keys, self._keys, other._keys))
    def inter(self, other):
        return _DafnySet._of(frozenset.intersection(self._keys, other._keys))
    def diff(self, other):
        return _DafnySet._of(frozenset.difference(self._keys, other._keys))
    def issubset(self, other, strict=False):
        return self._keys < other._keys if strict else self._keys <= other._keys
    def isdisjoint(self, other):
        return self._keys.isdisjoint(other._keys)
    def __eq__(self, other):
        return isinstance(other, _DafnySet) and self._keys == other._keys
    def __ne__(self, other): return not self.__eq__(other)
    def __le__(self, other): return self.issubset(other, False)
    def __lt__(self, other): return self.issubset(other, True)
    def __ge__(self, other): return other.issubset(self, False)
    def __gt__(self, other): return other.issubset(self, True)
    def __or__(self, other): return self.union(other)
    def __add__(self, other): return self.union(other)
    def __and__(self, other): return self.inter(other)
    def __mul__(self, other): return self.inter(other)
    def __sub__(self, other): return self.diff(other)

class _DafnyMultiSet:
    __slots__ = ("_counts",)
    def __init__(self, pairs=None):
        counts = {}
        if pairs is not None:
            for k, c in pairs:
                if c > 0:
                    dk = _DafnyKey(k)
                    prev = counts.get(dk)
                    if prev is None:
                        counts[dk] = (k, c)
                    else:
                        counts[dk] = (prev[0], prev[1] + c)
        self._counts = counts
    @property
    def _pairs(self):
        return list(self._counts.values())
    # Takes ownership of a fresh dict mapping _DafnyKey -> (orig_key, count).
    @classmethod
    def _from_counts(cls, counts):
        m = cls.__new__(cls)
        m._counts = counts
        return m
    @classmethod
    def from_iter(cls, it):
        return cls((x, 1) for x in it)
    def count(self, k):
        entry = self._counts.get(_DafnyKey(k))
        return entry[1] if entry is not None else 0
    def update(self, k, n):
        counts = dict(self._counts)
        dk = _DafnyKey(k)
        prev = counts.get(dk)
        # A key keeps its place and original representative when its count becomes zero.
        counts[dk] = (prev[0] if prev is not None else k, n)
        return _DafnyMultiSet._from_counts(counts)
    def __len__(self):
        return sum(c for _, c in self._counts.values())
    def __contains__(self, k):
        return self.count(k) > 0
    def __getitem__(self, k):
        return self.count(k)
    def __iter__(self):
        for k, c in self._counts.values():
            for _ in range(c):
                yield k
    def union(self, other):
        counts = {dk: (k, c) for dk, (k, c) in self._counts.items() if c > 0}
        for dk, (k, c) in other._counts.items():
            if c <= 0:
                continue
            prev = counts.get(dk)
            if prev is None:
                counts[dk] = (k, c)
            else:
                counts[dk] = (prev[0], prev[1] + c)
        return _DafnyMultiSet._from_counts(counts)
    def diff(self, other):
        counts = {}
        for dk, (k, c) in self._counts.items():
            oc = other._counts.get(dk)
            nc = c - (oc[1] if oc is not None else 0)
            if nc > 0:
                counts[dk] = (k, nc)
        return _DafnyMultiSet._from_counts(counts)
    def inter(self, other):
        counts = {}
        for dk, (k, c) in self._counts.items():
            oc = other._counts.get(dk)
            if oc is not None:
                nc = min(c, oc[1])
                if nc > 0:
                    counts[dk] = (k, nc)
        return _DafnyMultiSet._from_counts(counts)
    def issubset(self, other, strict=False):
        for dk, (_, c) in self._counts.items():
            oc = other._counts.get(dk)
            if c > (oc[1] if oc is not None else 0):
                return False
        if strict:
            return len(self) < len(other)
        return True
    def isdisjoint(self, other):
        for dk, (_, c) in self._counts.items():
            if c != 0:
                oc = other._counts.get(dk)
                if oc is not None and oc[1] != 0:
                    return False
        return True
    def __eq__(self, other):
        return isinstance(other, _DafnyMultiSet) and self.issubset(other, False) and other.issubset(self, False)
    def __ne__(self, other): return not self.__eq__(other)
    def __add__(self, other): return self.union(other)
    def __sub__(self, other): return self.diff(other)
    def __mul__(self, other): return self.inter(other)
    def __le__(self, other): return self.issubset(other, False)
    def __lt__(self, other): return self.issubset(other, True)
    def __ge__(self, other): return other.issubset(self, False)
    def __gt__(self, other): return other.issubset(self, True)

class _DafnyMap:
    __slots__ = ("_map",)
    def __init__(self, entries=None):
        mp = {}
        if entries is not None:
            for k, v in entries:
                mp[_DafnyKey(k)] = (k, v)
        self._map = mp
    @property
    def _entries(self):
        return list(self._map.values())
    # Takes ownership of a fresh dict mapping _DafnyKey -> (orig_key, val).
    @classmethod
    def _from_map(cls, mp):
        m = cls.__new__(cls)
        m._map = mp
        return m
    @classmethod
    def from_pairs(cls, it):
        return cls(it)
    def __len__(self):
        return len(self._map)
    def __contains__(self, k):
        return _DafnyKey(k) in self._map
    def __getitem__(self, k):
        entry = self._map.get(_DafnyKey(k))
        if entry is not None:
            return entry[1]
        raise KeyError(k)
    def __iter__(self):
        for ek, _ in self._map.values():
            yield ek
    def keys(self):
        return _DafnySet([ek for ek, _ in self._map.values()])
    def values(self):
        return _DafnySet(ev for _, ev in self._map.values())
    def items(self):
        return _DafnySet([_DafnyTuple((ek, ev)) for ek, ev in self._map.values()])
    def update(self, k, v):
        mp = dict(self._map)
        mp[_DafnyKey(k)] = (k, v)
        return _DafnyMap._from_map(mp)
    def union(self, other):
        mp = dict(self._map)
        for dk, pair in other._map.items():
            mp[dk] = pair
        return _DafnyMap._from_map(mp)
    def diff(self, keys):
        return _DafnyMap._from_map({dk: pair for dk, pair in self._map.items() if pair[0] not in keys})
    def __eq__(self, other):
        if not isinstance(other, _DafnyMap) or len(self._map) != len(other._map):
            return False
        for dk, (_, ev) in self._map.items():
            oentry = other._map.get(dk)
            if oentry is None or not _dafny_eq(oentry[1], ev):
                return False
        return True
    def __ne__(self, other): return not self.__eq__(other)
    def __add__(self, other): return self.union(other)
    def __sub__(self, keys): return self.diff(keys)

def _dafny_eq(a, b):
    a = _dafny_force(a)
    b = _dafny_force(b)
    if a is b:
        return True
    if a is None or b is None:
        return False
    if isinstance(a, _DafnyArray) or isinstance(b, _DafnyArray):
        return False
    if isinstance(a, bool) or isinstance(b, bool):
        return isinstance(a, bool) and isinstance(b, bool) and a == b
    if isinstance(a, int) and isinstance(b, int):
        return a == b
    if isinstance(a, float) and isinstance(b, float):
        return a == b
    if isinstance(a, _DafnyReal) and isinstance(b, _DafnyReal):
        return a.num * b.den == b.num * a.den
    if isinstance(a, _DafnyChar) and isinstance(b, _DafnyChar):
        return a.code == b.code
    if isinstance(a, str) and isinstance(b, str):
        return a == b
    if isinstance(a, str) and isinstance(b, list):
        return len(a) == len(b) and all(_dafny_eq(_DafnyChar(ca), cb) for ca, cb in zip(a, b))
    if isinstance(a, list) and isinstance(b, str):
        return _dafny_eq(b, a)
    if isinstance(a, _DafnySet) and isinstance(b, _DafnySet):
        return a == b
    if isinstance(a, _DafnyMap) and isinstance(b, _DafnyMap):
        return a == b
    if isinstance(a, _DafnyMultiSet) and isinstance(b, _DafnyMultiSet):
        return a == b
    if isinstance(a, tuple) and isinstance(b, tuple):
        return len(a) == len(b) and all(_dafny_eq(x, y) for x, y in zip(a, b))
    if isinstance(a, list) and isinstance(b, list):
        return len(a) == len(b) and all(_dafny_eq(x, y) for x, y in zip(a, b))
    if hasattr(a, "_dafny_dt") and hasattr(b, "_dafny_dt"):
        if a._dafny_dt != b._dafny_dt or a._tag != b._tag or len(a._fields) != len(b._fields):
            return False
        return all(_dafny_eq(getattr(a, k), getattr(b, k)) for k in a._fields)
    return False

def _dafny_cmp(a, b):
    a = _dafny_force(a)
    b = _dafny_force(b)
    if isinstance(a, bool) and isinstance(b, bool):
        return 0 if a == b else (1 if a else -1)
    if isinstance(a, int) and isinstance(b, int) and not isinstance(a, bool) and not isinstance(b, bool):
        return -1 if a < b else (1 if a > b else 0)
    if isinstance(a, _DafnyReal) and isinstance(b, _DafnyReal):
        x, y = a.num * b.den, b.num * a.den
        return -1 if x < y else (1 if x > y else 0)
    if isinstance(a, _DafnyChar) and isinstance(b, _DafnyChar):
        return -1 if a.code < b.code else (1 if a.code > b.code else 0)
    if isinstance(a, str) and isinstance(b, str):
        return -1 if a < b else (1 if a > b else 0)
    if isinstance(a, (list, tuple)) and isinstance(b, (list, tuple)):
        if isinstance(a, _DafnyArray) or isinstance(b, _DafnyArray):
            return None
        for x, y in zip(a, b):
            d = _dafny_cmp(x, y)
            if d is None:
                return None
            if d != 0:
                return d
        return -1 if len(a) < len(b) else (1 if len(a) > len(b) else 0)
    return None

def _dafny_str(v):
    v = _dafny_force(v)
    if v is None:
        return "null"
    if isinstance(v, bool):
        return "true" if v else "false"
    if isinstance(v, int):
        return str(v)
    if isinstance(v, float):
        return str(v)
    if isinstance(v, _DafnyReal):
        return v.to_string()
    if isinstance(v, _DafnyChar) and not _dafny_unicode_char:
        return v.val
    if isinstance(v, _DafnyChar):
        return "'" + _dafny_escape_char(v.val) + "'"
    if isinstance(v, str) and not _dafny_unicode_char:
        return v
    if isinstance(v, str):
        return "[" + ", ".join("'" + _dafny_escape_char(c) + "'" for c in v) + "]"
    if isinstance(v, _DafnySet):
        return "{" + ", ".join(_dafny_str(x) for x in v) + "}"
    if isinstance(v, _DafnyMultiSet):
        items = []
        for k, c in v._pairs:
            ks = _dafny_str(k)
            for _ in range(c):
                items.append(ks)
        return "multiset{" + ", ".join(items) + "}"
    if isinstance(v, _DafnyMap):
        return "map[" + ", ".join(f"{_dafny_str(k)} := {_dafny_str(val)}" for k, val in v.items()) + "]"
    if hasattr(v, "_dafny_dt"):
        if v._unwrapped and len(v._fields) == 1:
            return _dafny_str(getattr(v, v._fields[0]))
        label = v._display
        if v._is_co or len(v._fields) == 0:
            return label
        parts = []
        for k in v._fields:
            fv = getattr(v, k)
            if k in v._str_fields and _dafny_unicode_char:
                parts.append(_dafny_escape_str(fv))
            else:
                parts.append(_dafny_str(fv))
        return label + "(" + ", ".join(parts) + ")"
    if hasattr(v, "_dafny_class"):
        return v._dafny_class
    if isinstance(v, _DafnyTuple):
        if len(v) == 1:
            return _dafny_str(v[0]) if _dafny_optimize_wrappers else "(" + _dafny_str(v[0]) + ")"
        return "(" + ", ".join(_dafny_str(x) for x in v) + ")"
    if isinstance(v, list):
        if not _dafny_unicode_char and v and all(isinstance(c, _DafnyChar) for c in v):
            return "".join(c.val for c in v)
        return "[" + ", ".join(_dafny_str(x) for x in v) + "]"
    if callable(v):
        return "Function"
    return str(v)

# The value in each erased wrapper around `v`.
def _dafny_unwrap(v):
    v = _dafny_force(v)
    while hasattr(v, "_dafny_dt") and v._unwrapped and len(v._fields) == 1:
        v = _dafny_force(getattr(v, v._fields[0]))
    return v

def _dafny_str_raw(v):
    v = _dafny_unwrap(v)
    if isinstance(v, str):
        return v
    if not _dafny_unicode_char and isinstance(v, _DafnyChar):
        return v.val
    return _dafny_str(v)

def _dafny_print_str(v):
    v = _dafny_unwrap(v)
    if isinstance(v, list):
        return "".join(_dafny_char_val(c) for c in v)
    return _dafny_str_raw(v)

# Shows a string as its characters, because its static type is not a string.
def _dafny_print_value(v):
    v = _dafny_unwrap(v)
    # Without Unicode characters a string prints as one, whatever its static type is.
    return _dafny_str(v) if isinstance(v, str) and _dafny_unicode_char else _dafny_str_raw(v)

# Joins the two parts of each surrogate pair, and replaces a part that has no partner.
def _dafny_join_surrogates(s):
    if _dafny_unicode_char or s.isascii():
        return s
    return s.encode("utf-16-le", "surrogatepass").decode("utf-16-le", "replace")

def _dafny_print(*args):
    sys.stdout.write("".join(_dafny_join_surrogates(_dafny_str_raw(a)) for a in args))

def _dafny_div(a, b):
    if isinstance(a, _DafnyReal) and isinstance(b, _DafnyReal):
        return a / b
    r = a % b
    if r < 0:
        r += abs(b)
    return (a - r) // b

def _dafny_mod(a, b):
    r = a % b
    if r < 0:
        r += abs(b)
    return r

def _dafny_bv_mask(v, w):
    if w == 0:
        return 0
    return v & ((1 << w) - 1)

def _dafny_bv_rotl(v, shift, w):
    if w == 0:
        return 0
    mask = (1 << w) - 1
    k = shift % w
    v = v & mask
    return ((v << k) | (v >> (w - k))) & mask

def _dafny_bv_rotr(v, shift, w):
    if w == 0:
        return 0
    mask = (1 << w) - 1
    k = shift % w
    v = v & mask
    return ((v >> k) | (v << (w - k))) & mask

class _DafnyHalt(Exception):
    pass

def _dafny_expect(cond, at, msg):
    if not cond:
        raise _DafnyHalt(at + _dafny_str_raw(msg()))

def _dafny_main_arg(a):
    if _dafny_unicode_char:
        return a
    raw = a.encode("utf-16-le", "surrogatepass")
    return "".join(chr(raw[i] | raw[i + 1] << 8) for i in range(0, len(raw), 2))

def _dafny_run_main(main):
    try:
        main([_dafny_main_arg(a) for a in sys.argv])
    except _DafnyHalt as e:
        _dafny_print("[Program halted] " + str(e) + "\n")
        sys.exit(1)

def _dafny_search_limits():
    limit = 5
    while True:
        yield limit
        limit *= 2

def _dafny_next_or_err(it, msg="let-such-that found no witness"):
    try:
        return next(it)
    except StopIteration:
        raise AssertionError(msg)

def _dafny_len(v):
    if isinstance(v, _DafnyMultiSet):
        return len(v)
    return len(v)

def _dafny_concat(a, b):
    if isinstance(a, str) or isinstance(b, str):
        sa = a if isinstance(a, str) else "".join(_dafny_char_val(c) for c in a)
        sb = b if isinstance(b, str) else "".join(_dafny_char_val(c) for c in b)
        return sa + sb
    return list(a) + list(b)

def _dafny_seq_at(s, i):
    if isinstance(s, str):
        return _DafnyChar(s[i])
    return s[i]

def _dafny_seq_slice(s, lo, hi):
    return s[lo:hi]

def _dafny_seq_prefix(a, b, strict):
    if (len(a) >= len(b)) if strict else (len(a) > len(b)):
        return False
    if isinstance(a, str) and isinstance(b, str):
        return b.startswith(a)
    for i in range(len(a)):
        if not _dafny_eq(_dafny_seq_at(a, i), _dafny_seq_at(b, i)):
            return False
    return True

def _dafny_seq_has(s, x):
    if isinstance(s, str):
        return _dafny_char_val(x) in s
    return any(_dafny_eq(e, x) for e in s)

def _dafny_seq_update(s, idx, val):
    if isinstance(s, str):
        return s[:idx] + _dafny_char_val(val) + s[idx + 1:]
    c = list(s)
    c[idx] = val
    return c

def _dafny_iter_coll(c):
    if isinstance(c, _DafnySet):
        return list(c)
    if isinstance(c, _DafnyMap):
        return list(c.keys())
    if isinstance(c, _DafnyMultiSet):
        return [k for k, cnt in c._pairs if cnt > 0]
    if isinstance(c, str):
        return [_DafnyChar(ch) for ch in c]
    return c

def _dafny_int_up(lo):
    i = lo
    while True:
        yield i
        i += 1

def _dafny_int_down(hi):
    i = hi
    while True:
        yield i
        i -= 1

def _dafny_int_all():
    yield 0
    k = 1
    while True:
        yield -k
        yield k
        k += 1

def _dafny_is_type_obj(v, tname, nullable):
    if v is None:
        return nullable
    v = _dafny_force(v)
    return hasattr(v, "_dafny_types") and (tname in v._dafny_types)

def _dafny_dt_update(v, /, **kwargs):
    v = _dafny_force(v)
    return type(v)(*(kwargs.get(f, getattr(v, f)) for f in v._fields))

def _dafny_subsets(sup, strict=False):
    from itertools import combinations
    elems = list(sup)
    for n in range(len(elems) + (0 if strict else 1)):
        for part in combinations(elems, n):
            yield _DafnySet(part)
"#;
