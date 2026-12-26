use bayleaf_resolve::types::Ty;

use crate::common::CS_RESERVED;
use crate::dast::{CompiledProgram, escape_string_lit, sanitize_ident};

const CS_OBJECT_MEMBERS: &[&str] = &[
    "Equals",
    "GetHashCode",
    "GetType",
    "ToString",
    "ReferenceEquals",
    "MemberwiseClone",
    "Finalize",
    "DafnyProgram",
    "Main",
];

/// The C# name of a field, constant or destructor. C# does not allow a member with the name of its
/// enclosing type, and Dafny does, so the prefix keeps the two apart.
pub fn cs_member_ident(raw: &str) -> String {
    format!("_m_{}", sanitize_ident(raw, CS_RESERVED))
}

pub fn cs_ident(raw: &str) -> String {
    let s = sanitize_ident(raw, CS_RESERVED);
    if CS_OBJECT_MEMBERS.contains(&s.as_str()) {
        format!("d_{s}")
    } else {
        s
    }
}

pub fn clean_cs_int_lit(s: &str) -> String {
    if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        let clean = hex.replace('_', "");
        return format!("BigInteger.Parse(\"0{clean}\", NumberStyles.AllowHexSpecifier)");
    }
    let clean = s.replace('_', "");
    let stripped = clean.trim_start_matches('0');
    let digits = if stripped.is_empty() { "0" } else { stripped };
    digits.parse::<i64>().map_or_else(
        |_| format!("BigInteger.Parse(\"{digits}\")"),
        |n| format!("((BigInteger){n}L)"),
    )
}

pub fn cs_string_lit(s: &str, raw_units: Option<&[u16]>) -> String {
    raw_units.map_or_else(
        || format!("DafnyStr.FromString(\"{}\")", escape_string_lit(s, false)),
        |units| {
            let items: Vec<String> = units.iter().map(ToString::to_string).collect();
            format!("DafnyStr.FromUnits(new int[] {{{}}})", items.join(", "))
        },
    )
}

fn cs_display_ty(cp: &CompiledProgram<'_>, ty: &Ty) -> String {
    match cp.unwrap_ty(ty) {
        Ty::Bool => "System.Boolean".to_owned(),
        Ty::Int | Ty::Nat | Ty::Ordinal => "System.Numerics.BigInteger".to_owned(),
        Ty::Real => "Dafny.BigRational".to_owned(),
        Ty::Fp32 => "float".to_owned(),
        Ty::Fp64 => "double".to_owned(),
        Ty::Char => "System.Char".to_owned(),
        Ty::BitVec(w) => match w {
            0..=8 => "System.Byte".to_owned(),
            9..=16 => "System.UInt16".to_owned(),
            17..=32 => "System.UInt32".to_owned(),
            33..=64 => "System.UInt64".to_owned(),
            _ => "System.Numerics.BigInteger".to_owned(),
        },
        Ty::Seq(inner) => format!("Dafny.ISequence`1[{}]", cs_display_ty(cp, inner)),
        Ty::Set(inner) | Ty::ISet(inner) => {
            format!("Dafny.ISet`1[{}]", cs_display_ty(cp, inner))
        }
        Ty::MultiSet(inner) => format!("Dafny.IMultiSet`1[{}]", cs_display_ty(cp, inner)),
        Ty::Map(k, v) | Ty::IMap(k, v) => format!(
            "Dafny.IMap`2[{},{}]",
            cs_display_ty(cp, k),
            cs_display_ty(cp, v)
        ),
        Ty::Class { name, .. } | Ty::Newtype { name, .. } => {
            format!("_module.{name}")
        }
        Ty::Datatype { name, .. } | Ty::Trait { name, .. } => format!("_module._I{name}"),
        Ty::Tuple(elems) => format!(
            "System.ValueTuple`{}[{}]",
            elems.len(),
            elems
                .iter()
                .map(|e| cs_display_ty(cp, e))
                .collect::<Vec<_>>()
                .join(",")
        ),
        Ty::Arrow { params, ret, .. } => cs_arrow_display_name(cp, params, ret),
        _ => "System.Object".to_owned(),
    }
}

pub fn cs_arrow_display_name(cp: &CompiledProgram<'_>, params: &[Ty], ret: &Ty) -> String {
    let arity = params.len() + 1;
    let mut parts: Vec<String> = params.iter().map(|p| cs_display_ty(cp, p)).collect();
    parts.push(cs_display_ty(cp, ret));
    format!("System.Func`{arity}[{}]", parts.join(","))
}

pub const CS_PRELUDE: &str = r#"
    public static bool _optimizeWrappers = true;
    public static bool _unicodeChar = true;

    public interface IDafnyTyped {
        HashSet<string> _dafnyTypes { get; }
    }

    public sealed class DafnyChar {
        public readonly int Code;
        public DafnyChar(int code) { Code = code; }
        public DafnyChar(char c) { Code = c; }
        public string Val => Code <= 0xFFFF ? ((char)Code).ToString() : char.ConvertFromUtf32(Code);
        public DafnyChar Add(DafnyChar other) => new DafnyChar(Code + other.Code);
        public DafnyChar Sub(DafnyChar other) => new DafnyChar(Code - other.Code);
        public override bool Equals(object? obj) => obj is DafnyChar c && Code == c.Code;
        public override int GetHashCode() => Code;
        public override string ToString() => "'" + EscapeChar(Val) + "'";
        public static string EscapeChar(string c) => c switch {
            "\0" => "\\0",
            "\t" => "\\t",
            "\n" => "\\n",
            "\r" => "\\r",
            "\\" => "\\\\",
            "\"" => "\\\"",
            "'" => "\\'",
            _ => c
        };
    }

    public sealed class DafnyStr {
        public readonly int[] Codes;
        public DafnyStr(int[] codes) { Codes = codes; }
        public static DafnyStr FromString(string s) {
            if (!_unicodeChar) {
                var arr = new int[s.Length];
                for (int i = 0; i < s.Length; i++) arr[i] = s[i];
                return new DafnyStr(arr);
            }
            var list = new List<int>(s.Length);
            for (int i = 0; i < s.Length; i++) {
                if (char.IsHighSurrogate(s[i]) && i + 1 < s.Length && char.IsLowSurrogate(s[i + 1])) {
                    list.Add(char.ConvertToUtf32(s[i], s[i + 1]));
                    i++;
                } else {
                    list.Add(s[i]);
                }
            }
            return new DafnyStr(list.ToArray());
        }
        public static DafnyStr FromUnits(int[] units) => new DafnyStr(units);
        public static DafnyStr FromSeq(List<object?> elems) {
            var arr = new int[elems.Count];
            for (int i = 0; i < elems.Count; i++) arr[i] = DafnyCharCode(elems[i]);
            return new DafnyStr(arr);
        }
        public int Length => Codes.Length;
        public DafnyChar At(int idx) => new DafnyChar(Codes[idx]);
        public DafnyStr Slice(int? lo, int? hi) {
            int s = lo ?? 0;
            int e = hi ?? Codes.Length;
            if (s < 0) s = 0;
            if (e > Codes.Length) e = Codes.Length;
            if (e < s) e = s;
            var arr = new int[e - s];
            Array.Copy(Codes, s, arr, 0, e - s);
            return new DafnyStr(arr);
        }
        public DafnyStr Update(int idx, DafnyChar val) {
            var arr = (int[])Codes.Clone();
            arr[idx] = val.Code;
            return new DafnyStr(arr);
        }
        public DafnyStr Concat(DafnyStr other) {
            var arr = new int[Codes.Length + other.Codes.Length];
            Array.Copy(Codes, 0, arr, 0, Codes.Length);
            Array.Copy(other.Codes, 0, arr, Codes.Length, other.Codes.Length);
            return new DafnyStr(arr);
        }
        public bool Contains(DafnyChar c) {
            for (int i = 0; i < Codes.Length; i++) if (Codes[i] == c.Code) return true;
            return false;
        }
        public bool Prefix(DafnyStr other, bool strict) {
            if (strict ? Codes.Length >= other.Codes.Length : Codes.Length > other.Codes.Length) return false;
            for (int i = 0; i < Codes.Length; i++) if (Codes[i] != other.Codes[i]) return false;
            return true;
        }
        public string RawString() {
            var sb = new StringBuilder(Codes.Length);
            foreach (var c in Codes) sb.Append(c <= 0xFFFF ? ((char)c).ToString() : char.ConvertFromUtf32(c));
            return sb.ToString();
        }
        public string SeqString() {
            var parts = new string[Codes.Length];
            for (int i = 0; i < Codes.Length; i++) parts[i] = new DafnyChar(Codes[i]).ToString();
            return "[" + string.Join(", ", parts) + "]";
        }
        public string EscapedString() {
            var sb = new StringBuilder("\"");
            foreach (var c in Codes) {
                var ch = c <= 0xFFFF ? ((char)c).ToString() : char.ConvertFromUtf32(c);
                sb.Append(DafnyChar.EscapeChar(ch));
            }
            sb.Append('"');
            return sb.ToString();
        }
        public override bool Equals(object? obj) => DafnyEq(this, obj);
        public override int GetHashCode() {
            int hashCode = 0;
            for (int i = 0; i < Codes.Length; i++) {
                hashCode = (hashCode << 3) | (hashCode >> 29) ^ Codes[i];
            }
            return hashCode;
        }
        public override string ToString() => RawString();
    }

    public sealed class DafnyReal {
        public readonly BigInteger Num;
        public readonly BigInteger Den;
        public DafnyReal(BigInteger num, BigInteger den) {
            if (den < 0) { num = -num; den = -den; }
            Num = num;
            Den = den;
        }
        public static DafnyReal FromStr(string s) {
            s = s.Replace("_", "");
            bool neg = s.StartsWith('-');
            if (neg) s = s.Substring(1);
            int dot = s.IndexOf('.');
            string ip = dot >= 0 ? s.Substring(0, dot) : s;
            string fp = dot >= 0 ? s.Substring(dot + 1).TrimEnd('0') : "";
            var num = BigInteger.Parse((ip.Length == 0 ? "0" : ip) + fp);
            if (neg && num != 0) num = -num;
            var den = BigInteger.Pow(10, fp.Length);
            return new DafnyReal(num, den);
        }
        public static DafnyReal FromF64(double v) {
            ulong bits = (ulong)BitConverter.DoubleToInt64Bits(v);
            bool neg = (bits >> 63) != 0;
            int expBits = (int)((bits >> 52) & 0x7FFUL);
            ulong frac = bits & ((1UL << 52) - 1UL);
            ulong mant = expBits == 0 ? frac : ((1UL << 52) | frac);
            int exp = expBits == 0 ? -1074 : expBits - 1023 - 52;
            if (mant == 0) return new DafnyReal(BigInteger.Zero, BigInteger.One);
            while ((mant & 1UL) == 0 && exp < 0) { mant >>= 1; exp++; }
            BigInteger m = neg ? -new BigInteger(mant) : new BigInteger(mant);
            return exp >= 0 ? new DafnyReal(m << exp, BigInteger.One) : new DafnyReal(m, BigInteger.One << (-exp));
        }
        private static int BitLen(BigInteger x) {
            if (x.IsZero) return 0;
            byte[] bytes = x.ToByteArray(isUnsigned: true, isBigEndian: true);
            int b = bytes[0];
            int bits = 0;
            while (b != 0) { bits++; b >>= 1; }
            return (bytes.Length - 1) * 8 + bits;
        }
        private static double RatToFp(BigInteger num, BigInteger den, int prec, int emax, int minSub) {
            if (num.IsZero) return 0.0;
            bool neg = num.Sign < 0;
            BigInteger a = BigInteger.Abs(num);
            BigInteger b = BigInteger.Abs(den);
            int e = BitLen(a) - BitLen(b);
            bool ok = e >= 0 ? a >= (b << e) : (a << (-e)) >= b;
            if (!ok) e--;
            if (e > emax) return neg ? double.NegativeInfinity : double.PositiveInfinity;
            if (e < minSub - 1) return neg ? -0.0 : 0.0;
            int shift = Math.Max(e - (prec - 1), minSub);
            BigInteger numS = shift >= 0 ? a : (a << (-shift));
            BigInteger denS = shift >= 0 ? (b << shift) : b;
            BigInteger q = BigInteger.DivRem(numS, denS, out BigInteger rem);
            BigInteger twice = rem << 1;
            int cmp = twice.CompareTo(denS);
            if (cmp > 0 || (cmp == 0 && !q.IsEven)) q += 1;
            double mag = shift < -1022
                ? BitConverter.Int64BitsToDouble((long)(ulong)q)
                : (double)(ulong)q * BitConverter.Int64BitsToDouble((long)(((ulong)(shift + 1023)) << 52));
            return neg ? -mag : mag;
        }
        public double ToF64() => RatToFp(Num, Den, 53, 1023, -1074);
        public float ToF32() => (float)RatToFp(Num, Den, 24, 127, -149);
        // Uses the least common denominator and does not reduce the result, as Dafny does.
        public DafnyReal Add(DafnyReal b) {
            if (Num.IsZero) return b;
            if (b.Num.IsZero) return this;
            var gcd = BigInteger.GreatestCommonDivisor(Den, b.Den);
            var yy = b.Den / gcd;
            return new DafnyReal(Num * yy + b.Num * (Den / gcd), Den * yy);
        }
        public DafnyReal Sub(DafnyReal b) => Add(new DafnyReal(-b.Num, b.Den));
        public DafnyReal Mul(DafnyReal b) => new DafnyReal(Num * b.Num, Den * b.Den);
        public DafnyReal Div(DafnyReal b) => new DafnyReal(Num * b.Den, Den * b.Num);
        public DafnyReal Neg() => new DafnyReal(-Num, Den);
        public override bool Equals(object? obj) => DafnyEq(this, obj);
        public override int GetHashCode() => Num.GetHashCode() + 29 * Den.GetHashCode();
        public BigInteger Floor() {
            var q = BigInteger.Divide(Num, Den);
            var r = BigInteger.Remainder(Num, Den);
            return (Num < 0 && r != 0) ? q - 1 : q;
        }
        public int Cmp(DafnyReal b) {
            var x = Num * b.Den;
            var y = b.Num * Den;
            return x.CompareTo(y);
        }
        public override string ToString() {
            if (Num == 0) return "0.0";
            if (Den == 1) return Num.ToString() + ".0";
            var d = Den;
            int p2 = 0, p5 = 0;
            while (d % 2 == 0) { d /= 2; p2++; }
            while (d % 5 == 0) { d /= 5; p5++; }
            if (d != 1) return "(" + Num.ToString() + ".0 / " + Den.ToString() + ".0)";
            int k = Math.Max(p2, p5);
            var scaled = Num * BigInteger.Pow(2, k - p2) * BigInteger.Pow(5, k - p5);
            bool neg = scaled < 0;
            if (neg) scaled = -scaled;
            var digits = scaled.ToString().PadLeft(k + 1, '0');
            int cut = digits.Length - k;
            return (neg ? "-" : "") + digits.Substring(0, cut) + "." + digits.Substring(cut);
        }
    }

    public sealed class DafnyLazy {
        private readonly Func<object?> _fn;
        private object? _memo;
        private bool _done;
        public DafnyLazy(Func<object?> fn) { _fn = fn; }
        public object? Value() {
            if (!_done) { _memo = _fn(); _done = true; }
            return _memo;
        }
    }

    public static object? DafnyForce(object? v) {
        while (v is DafnyLazy l) v = l.Value();
        return v;
    }

    public sealed class DafnyArray {
        public readonly object?[] Data;
        public readonly int[] Dims;
        public DafnyArray(object?[] data, int[] dims) { Data = data; Dims = dims; }
        public static DafnyArray Empty(params int[] dims) => new DafnyArray(Array.Empty<object?>(), dims);
        public BigInteger Length(int dim) => dim < Dims.Length ? Dims[dim] : 0;
        private int FlatIndex(params object?[] idxs) {
            int pos = 0;
            for (int d = 0; d < idxs.Length; d++) {
                pos = pos * Dims[d] + (int)DafnyInt(idxs[d]);
            }
            return pos;
        }
        public object? Get(params object?[] idxs) => Data[FlatIndex(idxs)];
        public void Set(object? val, params object?[] idxs) { Data[FlatIndex(idxs)] = val; }
        public object? Slice(object? loObj, object? hiObj, bool isCharSeq) {
            int lo = loObj is null ? 0 : Math.Max(0, Math.Min(Data.Length, (int)DafnyInt(loObj)));
            int hi = hiObj is null ? Data.Length : Math.Max(lo, Math.Min(Data.Length, (int)DafnyInt(hiObj)));
            if (isCharSeq) {
                var arr = new int[hi - lo];
                for (int i = lo; i < hi; i++) arr[i - lo] = DafnyCharCode(Data[i]);
                return DafnyStr.FromUnits(arr);
            }
            var list = new List<object?>(hi - lo);
            for (int i = lo; i < hi; i++) list.Add(Data[i]);
            return new DafnySeq(list);
        }
    }

    public sealed class DafnySeq {
        public readonly List<object?> Elems;
        public DafnySeq(List<object?> elems) { Elems = elems; }
        public static DafnySeq FromArray(object?[] arr) => new DafnySeq(new List<object?>(arr));
        public static DafnySeq FromItems(params object?[] arr) => new DafnySeq(new List<object?>(arr));
        public int Count => Elems.Count;
        public object? At(int idx) => Elems[idx];
        public DafnySeq Slice(int? lo, int? hi) {
            int s = lo ?? 0;
            int e = hi ?? Elems.Count;
            if (s < 0) s = 0;
            if (e > Elems.Count) e = Elems.Count;
            if (e < s) e = s;
            var res = new List<object?>(e - s);
            for (int i = s; i < e; i++) res.Add(Elems[i]);
            return new DafnySeq(res);
        }
        public DafnySeq Update(int idx, object? val) {
            var res = new List<object?>(Elems);
            res[idx] = val;
            return new DafnySeq(res);
        }
        public DafnySeq Concat(DafnySeq other) {
            var res = new List<object?>(Elems.Count + other.Elems.Count);
            res.AddRange(Elems);
            res.AddRange(other.Elems);
            return new DafnySeq(res);
        }
        public bool Contains(object? x) {
            foreach (var e in Elems) if (DafnyEq(e, x)) return true;
            return false;
        }
        public bool Prefix(DafnySeq other, bool strict) {
            if (strict ? Elems.Count >= other.Elems.Count : Elems.Count > other.Elems.Count) return false;
            for (int i = 0; i < Elems.Count; i++) if (!DafnyEq(Elems[i], other.Elems[i])) return false;
            return true;
        }
        public override bool Equals(object? obj) => DafnyEq(this, obj);
        public override int GetHashCode() {
            int hashCode = 0;
            foreach (var e in Elems) hashCode = (hashCode << 3) | (hashCode >> 29) ^ DafnyHash(e);
            return hashCode;
        }
        public override string ToString() => DafnyToString(this);
    }

    private static int DafnyKeyHash(object? v) {
        v = DafnyForce(v);
        if (v is null) return 1001;
        if (v is BigInteger || v is int || v is long) return DafnyInt(v).GetHashCode();
        if (v is DafnyReal r) return unchecked(r.Num.GetHashCode() * 31 + r.Den.GetHashCode());
        if (v is DafnyStr s) {
            int hashCode = 1;
            foreach (var c in s.Codes) hashCode = (hashCode << 3) | (hashCode >> 29) ^ DafnyHash(new DafnyChar(c));
            return hashCode;
        }
        if (v is DafnySeq q) {
            int hashCode = 1;
            foreach (var e in q.Elems) hashCode = (hashCode << 3) | (hashCode >> 29) ^ DafnyKeyHash(e);
            return hashCode;
        }
        if (v is DafnyTuple t) {
            int hashCode = 1;
            foreach (var e in t.Elems) hashCode = (hashCode << 3) | (hashCode >> 29) ^ DafnyKeyHash(e);
            return hashCode;
        }
        if (v is DafnyDt d) {
            if (d._isCo) return 0;
            var vals = d._fieldValues();
            if (d._unwrapped && vals.Length == 1) return DafnyKeyHash(vals[0]);
            ulong hash = 5381;
            hash = unchecked((hash << 5) + hash + (ulong)d._tagIndex);
            foreach (var f in vals) hash = unchecked((hash << 5) + hash + (ulong)DafnyKeyHash(f));
            return unchecked((int)hash);
        }
        if (v is DafnySet set) {
            int h = 0;
            foreach (var e in set.Elems) h = unchecked(h + DafnyKeyHash(e));
            return h;
        }
        if (v is DafnyMultiSet ms) {
            int h = 0;
            foreach (var (k, c) in ms.Pairs) h = unchecked(h + (DafnyKeyHash(k) ^ c.GetHashCode()));
            return h;
        }
        if (v is DafnyMap m) {
            int h = 0;
            foreach (var (k, val) in m.Entries) h = unchecked(h + (DafnyKeyHash(k) ^ DafnyKeyHash(val)));
            return h;
        }
        return DafnyHash(v);
    }

    private readonly struct DafnyKeyBox : IEquatable<DafnyKeyBox> {
        public readonly object? Val;
        public readonly int Hash;
        public DafnyKeyBox(object? val) {
            var f = DafnyForce(val);
            Val = f;
            Hash = DafnyKeyHash(f);
        }
        public bool Equals(DafnyKeyBox other) => DafnyKeyEq(Val, other.Val);
        public override bool Equals(object? obj) => obj is DafnyKeyBox other && Equals(other);
        public override int GetHashCode() => Hash;
    }

    public sealed class DafnySet {
        public readonly List<object?> Elems;
        public DafnySet() { Elems = new List<object?>(); }
        public override bool Equals(object? obj) => DafnyEq(this, obj);
        public override int GetHashCode() {
            int hashCode = 1;
            foreach (var e in Elems) hashCode *= DafnyHash(e) + 3;
            return hashCode;
        }
        private HashSet<DafnyKeyBox>? _index;
        private HashSet<DafnyKeyBox> EnsureIndex() {
            if (_index != null) return _index;
            var hs = new HashSet<DafnyKeyBox>(Elems.Count);
            foreach (var e in Elems) hs.Add(new DafnyKeyBox(e));
            _index = hs;
            return hs;
        }
        public DafnySet(IEnumerable<object?> items) {
            Elems = new List<object?>();
            var seen = new HashSet<DafnyKeyBox>();
            foreach (var item in items) {
                if (seen.Add(new DafnyKeyBox(item))) Elems.Add(item);
            }
            if (Elems.Count >= 16) _index = seen;
        }
        // Takes ownership of a fresh list that has no duplicates under DafnyEq.
        private DafnySet(List<object?> unique, HashSet<DafnyKeyBox>? index) { Elems = unique; _index = index; }
        internal static DafnySet OfUnique(List<object?> unique) => new DafnySet(unique, null);
        public static DafnySet FromItems(params object?[] items) => new DafnySet(items);
        public int Count => Elems.Count;
        public bool Contains(object? x) {
            if (Elems.Count >= 16 || _index != null) return EnsureIndex().Contains(new DafnyKeyBox(x));
            foreach (var e in Elems) if (DafnyKeyEq(e, x)) return true;
            return false;
        }
        public DafnySet Union(DafnySet other) {
            var res = new List<object?>(Elems);
            if (Elems.Count + other.Elems.Count >= 16) {
                var seen = new HashSet<DafnyKeyBox>(EnsureIndex());
                foreach (var e in other.Elems) if (seen.Add(new DafnyKeyBox(e))) res.Add(e);
                return new DafnySet(res, seen);
            }
            foreach (var e in other.Elems) if (!Contains(e)) res.Add(e);
            return OfUnique(res);
        }
        public DafnySet Inter(DafnySet other) {
            var res = new List<object?>();
            foreach (var e in Elems) if (other.Contains(e)) res.Add(e);
            return OfUnique(res);
        }
        public DafnySet Diff(DafnySet other) {
            var res = new List<object?>();
            foreach (var e in Elems) if (!other.Contains(e)) res.Add(e);
            return OfUnique(res);
        }
        public bool IsSubset(DafnySet other, bool strict) {
            if (strict ? Elems.Count >= other.Elems.Count : Elems.Count > other.Elems.Count) return false;
            foreach (var e in Elems) if (!other.Contains(e)) return false;
            return true;
        }
        public bool IsDisjoint(DafnySet other) {
            foreach (var e in Elems) if (other.Contains(e)) return false;
            return true;
        }
        public IEnumerable<object?> Subsets(bool strict) {
            var lim = BigInteger.One << Elems.Count;
            if (strict) lim -= 1;
            for (BigInteger mask = 0; mask < lim; mask++) {
                var sub = new List<object?>();
                for (int i = 0; i < Elems.Count; i++) {
                    if (((mask >> i) & 1) != 0) sub.Add(Elems[i]);
                }
                yield return OfUnique(sub);
            }
        }
    }

    public sealed class DafnyMultiSet {
        public readonly List<(object? Key, BigInteger Count)> Pairs;
        private Dictionary<DafnyKeyBox, int>? _index;
        private Dictionary<DafnyKeyBox, int> EnsureIndex() {
            if (_index != null) return _index;
            var map = new Dictionary<DafnyKeyBox, int>(Pairs.Count);
            for (int i = 0; i < Pairs.Count; i++) map[new DafnyKeyBox(Pairs[i].Key)] = i;
            _index = map;
            return map;
        }
        public override bool Equals(object? obj) => DafnyEq(this, obj);
        public override int GetHashCode() => DafnyHashPairs(Pairs.ConvertAll(p => (p.Key, (object?)p.Count)));
        public DafnyMultiSet() { Pairs = new List<(object? Key, BigInteger Count)>(); }
        public DafnyMultiSet(IEnumerable<(object?, BigInteger)> pairs) {
            Pairs = new List<(object? Key, BigInteger Count)>();
            var map = new Dictionary<DafnyKeyBox, int>();
            foreach (var (k, c) in pairs) {
                if (c <= 0) continue;
                var kb = new DafnyKeyBox(k);
                if (map.TryGetValue(kb, out var idx)) {
                    Pairs[idx] = (Pairs[idx].Key, Pairs[idx].Count + c);
                } else {
                    map[kb] = Pairs.Count;
                    Pairs.Add((k, c));
                }
            }
            if (Pairs.Count >= 16) _index = map;
        }
        // Takes ownership of a fresh list with unique keys and positive counts.
        private DafnyMultiSet(List<(object? Key, BigInteger Count)> unique, Dictionary<DafnyKeyBox, int>? index) { Pairs = unique; _index = index; }
        private static DafnyMultiSet OfUnique(List<(object? Key, BigInteger Count)> unique) => new DafnyMultiSet(unique, null);
        public static DafnyMultiSet FromItems(params object?[] items) => FromIter(items);
        public static DafnyMultiSet FromIter(IEnumerable<object?> items) {
            var ps = new List<(object?, BigInteger)>();
            foreach (var x in items) ps.Add((x, BigInteger.One));
            return new DafnyMultiSet(ps);
        }
        public BigInteger CountOf(object? k) {
            if (Pairs.Count >= 16 || _index != null) {
                return EnsureIndex().TryGetValue(new DafnyKeyBox(k), out var idx) ? Pairs[idx].Count : BigInteger.Zero;
            }
            foreach (var (ek, ec) in Pairs) if (DafnyKeyEq(ek, k)) return ec;
            return BigInteger.Zero;
        }
        public BigInteger TotalCount {
            get {
                BigInteger s = 0;
                foreach (var (_, c) in Pairs) s += c;
                return s;
            }
        }
        public DafnyMultiSet Update(object? k, BigInteger n) {
            var ps = new List<(object?, BigInteger)>();
            foreach (var (ek, ec) in Pairs) if (!DafnyKeyEq(ek, k)) ps.Add((ek, ec));
            if (n > 0) ps.Add((k, n));
            return OfUnique(ps);
        }
        public DafnyMultiSet Union(DafnyMultiSet other) {
            var ps = new List<(object? Key, BigInteger Count)>(Pairs);
            var map = new Dictionary<DafnyKeyBox, int>(ps.Count + other.Pairs.Count);
            for (int i = 0; i < ps.Count; i++) map[new DafnyKeyBox(ps[i].Key)] = i;
            foreach (var (k, c) in other.Pairs) {
                var kb = new DafnyKeyBox(k);
                if (map.TryGetValue(kb, out var idx)) {
                    ps[idx] = (ps[idx].Key, ps[idx].Count + c);
                } else {
                    map[kb] = ps.Count;
                    ps.Add((k, c));
                }
            }
            return new DafnyMultiSet(ps, ps.Count >= 16 ? map : null);
        }
        public DafnyMultiSet Diff(DafnyMultiSet other) {
            var ps = new List<(object?, BigInteger)>();
            foreach (var (k, c) in Pairs) {
                var d = c - other.CountOf(k);
                if (d > 0) ps.Add((k, d));
            }
            return OfUnique(ps);
        }
        public DafnyMultiSet Inter(DafnyMultiSet other) {
            var ps = new List<(object?, BigInteger)>();
            foreach (var (k, c) in Pairs) {
                var d = BigInteger.Min(c, other.CountOf(k));
                if (d > 0) ps.Add((k, d));
            }
            return OfUnique(ps);
        }
        public bool IsSubset(DafnyMultiSet other, bool strict) {
            foreach (var (k, c) in Pairs) if (c > other.CountOf(k)) return false;
            return !strict || TotalCount < other.TotalCount;
        }
        public bool IsDisjoint(DafnyMultiSet other) {
            foreach (var (k, _) in Pairs) if (other.CountOf(k) > 0) return false;
            return true;
        }
    }

    public sealed class DafnyMap {
        public readonly List<(object? Key, object? Val)> Entries;
        private Dictionary<DafnyKeyBox, int>? _index;
        private Dictionary<DafnyKeyBox, int> EnsureIndex() {
            if (_index != null) return _index;
            var map = new Dictionary<DafnyKeyBox, int>(Entries.Count);
            for (int i = 0; i < Entries.Count; i++) map[new DafnyKeyBox(Entries[i].Key)] = i;
            _index = map;
            return map;
        }
        public override bool Equals(object? obj) => DafnyEq(this, obj);
        public override int GetHashCode() => DafnyHashPairs(Entries);
        public DafnyMap() { Entries = new List<(object? Key, object? Val)>(); }
        public DafnyMap(IEnumerable<(object?, object?)> entries) {
            Entries = new List<(object? Key, object? Val)>();
            var map = new Dictionary<DafnyKeyBox, int>();
            foreach (var (k, v) in entries) {
                var kb = new DafnyKeyBox(k);
                if (map.TryGetValue(kb, out var idx)) {
                    Entries[idx] = (k, v);
                } else {
                    map[kb] = Entries.Count;
                    Entries.Add((k, v));
                }
            }
            if (Entries.Count >= 16) _index = map;
        }
        // Takes ownership of a fresh list with unique keys.
        private DafnyMap(List<(object? Key, object? Val)> unique, Dictionary<DafnyKeyBox, int>? index) { Entries = unique; _index = index; }
        private static DafnyMap OfUnique(List<(object? Key, object? Val)> unique) => new DafnyMap(unique, null);
        public int Count => Entries.Count;
        public bool Contains(object? k) {
            if (Entries.Count >= 16 || _index != null) return EnsureIndex().ContainsKey(new DafnyKeyBox(k));
            foreach (var (ek, _) in Entries) if (DafnyKeyEq(ek, k)) return true;
            return false;
        }
        public object? Get(object? k) {
            if (Entries.Count >= 16 || _index != null) {
                if (EnsureIndex().TryGetValue(new DafnyKeyBox(k), out var idx)) return Entries[idx].Val;
                throw new KeyNotFoundException();
            }
            foreach (var (ek, ev) in Entries) if (DafnyKeyEq(ek, k)) return ev;
            throw new KeyNotFoundException();
        }
        public DafnyMap Update(object? k, object? v) {
            var es = new List<(object? Key, object? Val)>(Entries);
            if (Entries.Count >= 16 || _index != null) {
                var map = new Dictionary<DafnyKeyBox, int>(EnsureIndex());
                var kb = new DafnyKeyBox(k);
                if (map.TryGetValue(kb, out var idx)) {
                    es[idx] = (k, v);
                } else {
                    map[kb] = es.Count;
                    es.Add((k, v));
                }
                return new DafnyMap(es, map);
            }
            for (int i = 0; i < es.Count; i++) {
                if (DafnyKeyEq(es[i].Key, k)) {
                    es[i] = (k, v);
                    return OfUnique(es);
                }
            }
            es.Add((k, v));
            return OfUnique(es);
        }
        public DafnyMap Union(DafnyMap other) {
            var es = new List<(object? Key, object? Val)>(Entries);
            var map = new Dictionary<DafnyKeyBox, int>(es.Count + other.Entries.Count);
            for (int i = 0; i < es.Count; i++) map[new DafnyKeyBox(es[i].Key)] = i;
            foreach (var (k, v) in other.Entries) {
                var kb = new DafnyKeyBox(k);
                if (map.TryGetValue(kb, out var idx)) {
                    es[idx] = (k, v);
                } else {
                    map[kb] = es.Count;
                    es.Add((k, v));
                }
            }
            return new DafnyMap(es, es.Count >= 16 ? map : null);
        }
        public DafnyMap Diff(DafnySet keys) {
            var es = new List<(object?, object?)>();
            foreach (var (ek, ev) in Entries) if (!keys.Contains(ek)) es.Add((ek, ev));
            return OfUnique(es);
        }
        public DafnySet Keys() {
            var ks = new List<object?>(Entries.Count);
            foreach (var (ek, _) in Entries) ks.Add(ek);
            return DafnySet.OfUnique(ks);
        }
        public DafnySet Values() {
            var vs = new List<object?>(Entries.Count);
            foreach (var (_, ev) in Entries) vs.Add(ev);
            return new DafnySet(vs);
        }
        public DafnySet Items() {
            var its = new List<object?>(Entries.Count);
            foreach (var (ek, ev) in Entries) its.Add(new DafnyTuple(ek, ev));
            return DafnySet.OfUnique(its);
        }
    }

    public sealed record DafnyTuple(params object?[] Elems) {
        public bool Equals(DafnyTuple? other) {
            if (other is null || Elems.Length != other.Elems.Length) return false;
            for (int i = 0; i < Elems.Length; i++) {
                if (!DafnyEq(Elems[i], other.Elems[i])) return false;
            }
            return true;
        }
        public override int GetHashCode() =>
            _optimizeWrappers && Elems.Length == 1 ? DafnyHash(Elems[0]) : DafnyHashFields(0, Elems);
        public override string ToString() => DafnyToString(this);
    }

    public sealed class DafnyFn {
        public readonly Func<object?[], object?> Call;
        public readonly string Display;
        public DafnyFn(Func<object?[], object?> call, string display = "Function") {
            Call = call;
            Display = display;
        }
        public object? Apply(params object?[] args) => Call(args);
        public override string ToString() => Display;
    }

    public abstract class DafnyDt : IDafnyTyped {
        public abstract string _dafnyDt { get; }
        public abstract string _tag { get; }
        public abstract int _tagIndex { get; }
        public abstract string _display { get; }
        public abstract bool _unwrapped { get; }
        public abstract bool _isCo { get; }
        public abstract HashSet<string> _strFields { get; }
        public abstract string[] _fieldNames { get; }
        public abstract HashSet<string> _dafnyTypes { get; }
        public abstract object?[] _fieldValues();
        public abstract DafnyDt _dafnyUpdate(params (string Key, object? Val)[] updates);
        public override bool Equals(object? obj) => DafnyEq(this, obj);
        public override int GetHashCode() {
            // The fields of a codatatype can be infinite.
            if (_isCo) return 0;
            var vals = _fieldValues();
            return _unwrapped && vals.Length == 1 ? DafnyHash(vals[0]) : DafnyHashFields(_tagIndex, vals);
        }
        public override string ToString() => DafnyToString(this);
    }

    public static bool DafnyBool(object? v) => (bool)DafnyForce(v)!;
    public static BigInteger DafnyInt(object? v) {
        v = DafnyForce(v);
        if (v is BigInteger bi) return bi;
        if (v is int i) return i;
        if (v is long l) return l;
        if (v is DafnyChar c) return c.Code;
        throw new InvalidCastException("Expected BigInteger, got " + (v?.GetType().Name ?? "null"));
    }
    public static int DafnyCharCode(object? v) {
        v = DafnyForce(v);
        if (v is DafnyChar c) return c.Code;
        if (v is char ch) return ch;
        return (int)DafnyInt(v);
    }
    public static DafnyReal DafnyAsReal(object? v) {
        v = DafnyForce(v);
        if (v is DafnyReal r) return r;
        return new DafnyReal(DafnyInt(v), BigInteger.One);
    }
    public static DafnyStr DafnyAsStr(object? v) {
        v = DafnyForce(v);
        if (v is DafnyStr s) return s;
        if (v is DafnySeq q) return DafnyStr.FromSeq(q.Elems);
        if (v is string st) return DafnyStr.FromString(st);
        throw new InvalidCastException("Expected DafnyStr");
    }

    // Dafny's sets and maps use the hash code first, and equal reals can have different ones: 1.0 is
    // not 2.0 / 2.0 there.
    static bool DafnyKeyEq(object? a, object? b) => DafnyEq(a, b) && DafnySameReals(a, b);
    private static bool DafnySameReals(object? a, object? b) {
        a = DafnyForce(a);
        b = DafnyForce(b);
        if (ReferenceEquals(a, b)) return true;
        if (a is DafnyReal ra && b is DafnyReal rb) return ra.Num == rb.Num && ra.Den == rb.Den;
        if (a is DafnySeq qa && b is DafnySeq qb) {
            for (int i = 0; i < qa.Elems.Count; i++) if (!DafnySameReals(qa.Elems[i], qb.Elems[i])) return false;
        }
        if (a is DafnyMap ma && b is DafnyMap mb) {
            foreach (var (k, v) in ma.Entries) {
                bool matched = false;
                foreach (var (ok, ov) in mb.Entries) {
                    if (DafnyEq(k, ok)) {
                        if (!DafnySameReals(k, ok) || !DafnySameReals(v, ov)) return false;
                        matched = true;
                        break;
                    }
                }
                if (!matched) return false;
            }
        }
        if (a is DafnySet sa && b is DafnySet sb) {
            foreach (var e in sa.Elems) {
                bool matched = false;
                foreach (var f in sb.Elems) {
                    if (DafnyKeyEq(e, f)) { matched = true; break; }
                }
                if (!matched) return false;
            }
        }
        if (a is DafnyMultiSet msa && b is DafnyMultiSet msb) {
            foreach (var (k, _) in msa.Pairs) {
                bool matched = false;
                foreach (var (ok, _) in msb.Pairs) {
                    if (DafnyKeyEq(k, ok)) { matched = true; break; }
                }
                if (!matched) return false;
            }
        }
        object?[] va = [], vb = [];
        if (a is DafnyTuple ta && b is DafnyTuple tb) { va = ta.Elems; vb = tb.Elems; }
        if (a is DafnyDt da && b is DafnyDt db) { va = da._fieldValues(); vb = db._fieldValues(); }
        for (int i = 0; i < va.Length; i++) if (!DafnySameReals(va[i], vb[i])) return false;
        return true;
    }

    public static bool DafnyEq(object? a, object? b) {
        if (ReferenceEquals(a, b)) return true;
        if (a is BigInteger bia && b is BigInteger bib) return bia == bib;
        if (a is bool baa && b is bool bbb) return baa == bbb;
        a = DafnyForce(a);
        b = DafnyForce(b);
        if (ReferenceEquals(a, b)) return true;
        if (a is null || b is null) return false;
        if (a is DafnyArray || b is DafnyArray) return false;
        if (a is bool ba && b is bool bb) return ba == bb;
        if ((a is BigInteger || a is int || a is long) && (b is BigInteger || b is int || b is long))
            return DafnyInt(a) == DafnyInt(b);
        if (a is DafnyReal ra && b is DafnyReal rb) return ra.Num * rb.Den == rb.Num * ra.Den;
        if (a is DafnyChar ca && b is DafnyChar cb) return ca.Code == cb.Code;
        if (a is DafnyStr sa && b is DafnyStr sb) {
            if (sa.Codes.Length != sb.Codes.Length) return false;
            for (int i = 0; i < sa.Codes.Length; i++) if (sa.Codes[i] != sb.Codes[i]) return false;
            return true;
        }
        if (a is DafnyStr sa2 && b is DafnySeq qb2) {
            if (sa2.Codes.Length != qb2.Elems.Count) return false;
            for (int i = 0; i < sa2.Codes.Length; i++) if (sa2.Codes[i] != DafnyCharCode(qb2.Elems[i])) return false;
            return true;
        }
        if (a is DafnySeq qa2 && b is DafnyStr sb2) return DafnyEq(sb2, qa2);
        if (a is DafnySeq qa && b is DafnySeq qb) {
            if (qa.Elems.Count != qb.Elems.Count) return false;
            for (int i = 0; i < qa.Elems.Count; i++) if (!DafnyEq(qa.Elems[i], qb.Elems[i])) return false;
            return true;
        }
        if (a is DafnyTuple ta && b is DafnyTuple tb) return ta.Equals(tb);
        if (a is DafnySet sta && b is DafnySet stb) return sta.Count == stb.Count && sta.IsSubset(stb, false);
        if (a is DafnyMultiSet msa && b is DafnyMultiSet msb) return msa.IsSubset(msb, false) && msb.IsSubset(msa, false);
        if (a is DafnyMap ma && b is DafnyMap mb) {
            if (ma.Count != mb.Count) return false;
            foreach (var (k, v) in ma.Entries) if (!mb.Contains(k) || !DafnyEq(mb.Get(k), v)) return false;
            return true;
        }
        if (a is DafnyDt da && b is DafnyDt db) {
            if (da._dafnyDt != db._dafnyDt || da._tag != db._tag) return false;
            var va = da._fieldValues();
            var vb = db._fieldValues();
            if (va.Length != vb.Length) return false;
            for (int i = 0; i < va.Length; i++) if (!DafnyEq(va[i], vb[i])) return false;
            return true;
        }
        return false;
    }

    public static int? DafnyCmp(object? a, object? b) {
        if (a is BigInteger bia && b is BigInteger bib) return bia.CompareTo(bib);
        if (a is bool baa && b is bool bbb) return baa == bbb ? 0 : (baa ? 1 : -1);
        a = DafnyForce(a);
        b = DafnyForce(b);
        if (a is bool ba && b is bool bb) return ba == bb ? 0 : (ba ? 1 : -1);
        if ((a is BigInteger || a is int || a is long) && (b is BigInteger || b is int || b is long))
            return DafnyInt(a).CompareTo(DafnyInt(b));
        if (a is DafnyReal ra && b is DafnyReal rb) return ra.Cmp(rb);
        if (a is DafnyChar ca && b is DafnyChar cb) return ca.Code.CompareTo(cb.Code);
        if (a is DafnyStr sa && b is DafnyStr sb) {
            int n = Math.Min(sa.Codes.Length, sb.Codes.Length);
            for (int i = 0; i < n; i++) {
                int d = sa.Codes[i].CompareTo(sb.Codes[i]);
                if (d != 0) return d;
            }
            return sa.Codes.Length.CompareTo(sb.Codes.Length);
        }
        if (a is DafnySeq qa && b is DafnySeq qb) {
            int n = Math.Min(qa.Elems.Count, qb.Elems.Count);
            for (int i = 0; i < n; i++) {
                var d = DafnyCmp(qa.Elems[i], qb.Elems[i]);
                if (d is null) return null;
                if (d != 0) return d;
            }
            return qa.Elems.Count.CompareTo(qb.Elems.Count);
        }
        if (a is DafnyTuple ta && b is DafnyTuple tb) {
            int n = Math.Min(ta.Elems.Length, tb.Elems.Length);
            for (int i = 0; i < n; i++) {
                var d = DafnyCmp(ta.Elems[i], tb.Elems[i]);
                if (d is null) return null;
                if (d != 0) return d;
            }
            return ta.Elems.Length.CompareTo(tb.Elems.Length);
        }
        return null;
    }

    public static bool DafnyLess(object? a, object? b, bool orEq) {
        a = DafnyForce(a);
        b = DafnyForce(b);
        if (a is DafnySet sa && b is DafnySet sb) return sa.IsSubset(sb, !orEq);
        if (a is DafnyMultiSet msa && b is DafnyMultiSet msb) return msa.IsSubset(msb, !orEq);
        if (a is DafnyStr || a is DafnySeq || b is DafnyStr || b is DafnySeq) return DafnySeqPrefix(a, b, !orEq);
        var d = DafnyCmp(a, b) ?? 0;
        return orEq ? d <= 0 : d < 0;
    }

    // The hash codes are those of Dafny's runtime, because they give the print order of
    // collections.
    public static int DafnyHash(object? v) {
        v = DafnyForce(v);
        return v is null ? 1001 : v.GetHashCode();
    }
    public static int DafnyHashFields(int tagIndex, object?[] fields) {
        ulong hash = 5381;
        hash = unchecked((hash << 5) + hash + (ulong)tagIndex);
        foreach (var f in fields) hash = unchecked((hash << 5) + hash + (ulong)DafnyHash(f));
        return unchecked((int)hash);
    }
    public static int DafnyHashPairs(List<(object? Key, object? Val)> pairs) {
        int hashCode = 1;
        foreach (var (k, v) in pairs) {
            int key = DafnyHash(k);
            key = (key << 3) | (key >> 29) ^ DafnyHash(v);
            hashCode *= key + 3;
        }
        return hashCode;
    }
    // Null comes first, and values with equal hash codes stay in insertion order.
    private static IEnumerable<T> DafnyHashOrder<T>(IEnumerable<T> items, Func<T, object?> key) =>
        items.OrderBy(x => key(x) is null ? 0 : 1).ThenBy(x => DafnyHash(key(x)));

    public static string DafnyToString(object? v) {
        v = DafnyForce(v);
        if (v is null) return "null";
        if (v is bool b) return b ? "true" : "false";
        if (v is BigInteger bi) return bi.ToString();
        if (v is int i) return i.ToString();
        if (v is long l) return l.ToString();
        if (v is DafnyReal r) return r.ToString();
        if (v is DafnyChar c) return _unicodeChar ? c.ToString() : c.Val;
        if (v is DafnyStr s) return _unicodeChar ? s.SeqString() : s.RawString();
        // Without Unicode characters a sequence of characters prints as a string, as in Dafny.
        if (!_unicodeChar && v is DafnySeq q && q.Elems.Any() && q.Elems.All(e => e is DafnyChar)) return DafnyStr.FromSeq(q.Elems).RawString();
        if (v is string st) return DafnyStr.FromString(st).SeqString();
        if (v is DafnySet ds) {
            return "{" + string.Join(", ", DafnyHashOrder(ds.Elems, x => x).Select(DafnyToString)) + "}";
        }
        if (v is DafnyMultiSet ms) {
            var parts = new List<string>();
            foreach (var (key, cnt) in DafnyHashOrder(ms.Pairs, p => p.Key)) {
                var ks = DafnyToString(key);
                for (BigInteger j = 0; j < cnt; j++) parts.Add(ks);
            }
            return "multiset{" + string.Join(", ", parts) + "}";
        }
        if (v is DafnyMap mp) {
            var parts = DafnyHashOrder(mp.Entries, p => p.Key)
                .Select(p => DafnyToString(p.Key) + " := " + DafnyToString(p.Val));
            return "map[" + string.Join(", ", parts) + "]";
        }
        if (v is DafnyDt dt) {
            var vals = dt._fieldValues();
            if (dt._unwrapped && vals.Length == 1) return DafnyToString(vals[0]);
            if (dt._isCo || vals.Length == 0) return dt._display;
            var parts = new string[vals.Length];
            for (int k = 0; k < vals.Length; k++) {
                parts[k] = _unicodeChar && dt._strFields.Contains(dt._fieldNames[k]) ? DafnyAsStr(vals[k]).EscapedString() : DafnyToString(vals[k]);
            }
            return dt._display + "(" + string.Join(", ", parts) + ")";
        }
        if (v is DafnyTuple tup) {
            if (tup.Elems.Length == 1) return _optimizeWrappers ? DafnyToString(tup.Elems[0]) : "(" + DafnyToString(tup.Elems[0]) + ")";
            var parts = new string[tup.Elems.Length];
            for (int k = 0; k < tup.Elems.Length; k++) parts[k] = DafnyToString(tup.Elems[k]);
            return "(" + string.Join(", ", parts) + ")";
        }
        if (v is DafnySeq seq) {
            var parts = new string[seq.Elems.Count];
            for (int k = 0; k < seq.Elems.Count; k++) parts[k] = DafnyToString(seq.Elems[k]);
            return "[" + string.Join(", ", parts) + "]";
        }
        if (v is DafnyFn fn) return fn.Display;
        return v.ToString() ?? "";
    }

    // The value in each erased wrapper around `v`.
    static object? _dafnyUnwrap(object? v) {
        v = DafnyForce(v);
        while (v is DafnyDt dt && dt._unwrapped) {
            var vals = dt._fieldValues();
            if (vals.Length != 1) break;
            v = DafnyForce(vals[0]);
        }
        return v;
    }

    public static string DafnyStrRaw(object? v) {
        v = _dafnyUnwrap(v);
        if (v is string st) return st;
        if (!_unicodeChar && v is DafnyChar c) return c.Val;
        return DafnyToString(v);
    }

    // The text of a string, as a C# string.
    public static object? DafnyPrintStr(object? v) {
        v = _dafnyUnwrap(v);
        if (v is DafnySeq q) v = DafnyStr.FromSeq(q.Elems);
        return v is DafnyStr s ? s.RawString() : v;
    }

    public static void DafnyPrint(params object?[] args) {
        foreach (var a in args) Console.Write(DafnyStrRaw(a));
    }

    public static object? DafnyAdd(object? a, object? b) {
        if (a is BigInteger bia && b is BigInteger bib) return bia + bib;
        a = DafnyForce(a);
        b = DafnyForce(b);
        if (a is BigInteger bia2 && b is BigInteger bib2) return bia2 + bib2;
        if (a is DafnyReal ra && b is DafnyReal rb) return ra.Add(rb);
        if (a is DafnyChar ca && b is DafnyChar cb) return ca.Add(cb);
        if (a is DafnyStr || b is DafnyStr) return DafnyAsStr(a).Concat(DafnyAsStr(b));
        if (a is DafnySeq qa && b is DafnySeq qb) return qa.Concat(qb);
        if (a is DafnySet sa && b is DafnySet sb) return sa.Union(sb);
        if (a is DafnyMultiSet msa && b is DafnyMultiSet msb) return msa.Union(msb);
        if (a is DafnyMap ma && b is DafnyMap mb) return ma.Union(mb);
        return DafnyInt(a) + DafnyInt(b);
    }
    public static object? DafnySub(object? a, object? b) {
        if (a is BigInteger bia && b is BigInteger bib) return bia - bib;
        a = DafnyForce(a);
        b = DafnyForce(b);
        if (a is BigInteger bia2 && b is BigInteger bib2) return bia2 - bib2;
        if (a is DafnyReal ra && b is DafnyReal rb) return ra.Sub(rb);
        if (a is DafnyChar ca && b is DafnyChar cb) return ca.Sub(cb);
        if (a is DafnySet sa && b is DafnySet sb) return sa.Diff(sb);
        if (a is DafnyMultiSet msa && b is DafnyMultiSet msb) return msa.Diff(msb);
        if (a is DafnyMap ma && b is DafnySet ks) return ma.Diff(ks);
        return DafnyInt(a) - DafnyInt(b);
    }
    public static object? DafnyMul(object? a, object? b) {
        if (a is BigInteger bia && b is BigInteger bib) return bia * bib;
        a = DafnyForce(a);
        b = DafnyForce(b);
        if (a is BigInteger bia2 && b is BigInteger bib2) return bia2 * bib2;
        if (a is DafnyReal ra && b is DafnyReal rb) return ra.Mul(rb);
        if (a is DafnySet sa && b is DafnySet sb) return sa.Inter(sb);
        if (a is DafnyMultiSet msa && b is DafnyMultiSet msb) return msa.Inter(msb);
        return DafnyInt(a) * DafnyInt(b);
    }
    public static object? DafnyDiv(object? a, object? b) {
        a = DafnyForce(a);
        b = DafnyForce(b);
        if (a is DafnyReal ra && b is DafnyReal rb) return ra.Div(rb);
        var ia = DafnyInt(a);
        var ib = DafnyInt(b);
        var r = BigInteger.Remainder(ia, ib);
        if (r < 0) return BigInteger.Divide(ia - (r + BigInteger.Abs(ib)), ib);
        return BigInteger.Divide(ia, ib);
    }
    public static BigInteger DafnyMod(object? a, object? b) {
        var ia = DafnyInt(a);
        var ib = DafnyInt(b);
        var r = BigInteger.Remainder(ia, ib);
        return r < 0 ? r + BigInteger.Abs(ib) : r;
    }
    public static BigInteger DafnyBvMask(BigInteger v, int w) {
        if (w <= 0) return BigInteger.Zero;
        return v & ((BigInteger.One << w) - 1);
    }
    public static BigInteger DafnyBvRotl(object? a, object? shift, int w) {
        if (w <= 0) return BigInteger.Zero;
        var mask = (BigInteger.One << w) - 1;
        int k = (int)(DafnyInt(shift) % w);
        var v = DafnyInt(a) & mask;
        return ((v << k) | (v >> (w - k))) & mask;
    }
    public static BigInteger DafnyBvRotr(object? a, object? shift, int w) {
        if (w <= 0) return BigInteger.Zero;
        var mask = (BigInteger.One << w) - 1;
        int k = (int)(DafnyInt(shift) % w);
        var v = DafnyInt(a) & mask;
        return ((v >> k) | (v << (w - k))) & mask;
    }
    public static BigInteger DafnyLen(object? v) {
        v = DafnyForce(v);
        if (v is DafnyStr s) return s.Length;
        if (v is DafnySeq q) return q.Count;
        if (v is DafnySet st) return st.Count;
        if (v is DafnyMultiSet ms) return ms.TotalCount;
        if (v is DafnyMap mp) return mp.Count;
        if (v is DafnyArray a) return a.Length(0);
        return 0;
    }
    public static object? DafnySeqAt(object? s, object? i) {
        s = DafnyForce(s);
        if (s is DafnyMap m) return m.Get(i);
        if (s is DafnyMultiSet ms) return ms.CountOf(i);
        int idx = (int)DafnyInt(i);
        if (s is DafnyStr st) return st.At(idx);
        if (s is DafnySeq q) return q.At(idx);
        if (s is DafnyArray a) return a.Get(idx);
        throw new InvalidCastException("Cannot index " + (s?.GetType().Name ?? "null"));
    }
    public static object? DafnySeqSlice(object? s, object? loObj, object? hiObj, bool isCharSeq) {
        s = DafnyForce(s);
        int? lo = loObj is null ? null : (int)DafnyInt(loObj);
        int? hi = hiObj is null ? null : (int)DafnyInt(hiObj);
        if (s is DafnyStr st) return st.Slice(lo, hi);
        if (s is DafnyArray a) return a.Slice(loObj, hiObj, isCharSeq);
        if (s is DafnySeq q) {
            var sl = q.Slice(lo, hi);
            return isCharSeq ? DafnyStr.FromSeq(sl.Elems) : sl;
        }
        throw new InvalidCastException("Cannot slice");
    }
    public static object? DafnySeqUpdate(object? s, object? idx, object? val) {
        s = DafnyForce(s);
        if (s is DafnyMap m) return m.Update(idx, val);
        if (s is DafnyMultiSet ms) return ms.Update(idx, DafnyInt(val));
        int i = (int)DafnyInt(idx);
        if (s is DafnyStr st) return st.Update(i, (DafnyChar)DafnyForce(val)!);
        if (s is DafnySeq q) return q.Update(i, val);
        throw new InvalidCastException("Cannot update");
    }
    public static bool DafnySeqPrefix(object? a, object? b, bool strict) {
        a = DafnyForce(a);
        b = DafnyForce(b);
        if (a is DafnyStr sa && b is DafnyStr sb) return sa.Prefix(sb, strict);
        if (a is DafnyStr || b is DafnyStr) return DafnyAsStr(a).Prefix(DafnyAsStr(b), strict);
        if (a is DafnySeq qa && b is DafnySeq qb) return qa.Prefix(qb, strict);
        return false;
    }
    public static bool DafnyHas(object? coll, object? elem) {
        coll = DafnyForce(coll);
        if (coll is DafnySet st) return st.Contains(elem);
        if (coll is DafnyMultiSet ms) return ms.CountOf(elem) > 0;
        if (coll is DafnyMap mp) return mp.Contains(elem);
        if (coll is DafnyStr s) return s.Contains((DafnyChar)DafnyForce(elem)!);
        if (coll is DafnySeq q) return q.Contains(elem);
        return false;
    }
    public static bool DafnyDisjoint(object? a, object? b) {
        a = DafnyForce(a);
        b = DafnyForce(b);
        if (a is DafnySet sa && b is DafnySet sb) return sa.IsDisjoint(sb);
        if (a is DafnyMultiSet msa && b is DafnyMultiSet msb) return msa.IsDisjoint(msb);
        return true;
    }
    /// <summary>A failed `expect`.</summary>
    public sealed class DafnyHalt : Exception {
        public DafnyHalt(string message) : base(message) { }
    }
    public static int DafnyRunMain(Action main) {
        try {
            main();
            return 0;
        } catch (DafnyHalt e) {
            Console.WriteLine("[Program halted] " + e.Message);
            return 1;
        }
    }
    public static object? DafnyMainArgs(string[] args) {
        var all = new object?[args.Length + 1];
        all[0] = DafnyStr.FromString("dotnet");
        for (var i = 0; i < args.Length; i++) all[i + 1] = DafnyStr.FromString(args[i]);
        return DafnySeq.FromItems(all);
    }
    public static bool DafnyIsTypeObj(object? v, string tname, bool nullable) {
        if (v is null) return nullable;
        v = DafnyForce(v);
        return v is IDafnyTyped t && t._dafnyTypes.Contains(tname);
    }
    public static IEnumerable<object?> DafnyIterColl(object? c) {
        c = DafnyForce(c);
        if (c is DafnySet s) return DafnyHashOrder(s.Elems, x => x);
        if (c is DafnySeq q) return q.Elems;
        if (c is DafnyStr st) {
            var list = new List<object?>(st.Codes.Length);
            for (int i = 0; i < st.Codes.Length; i++) list.Add(new DafnyChar(st.Codes[i]));
            return list;
        }
        if (c is DafnyMap m) {
            var list = new List<object?>(m.Entries.Count);
            foreach (var (k, _) in DafnyHashOrder(m.Entries, p => p.Key)) list.Add(k);
            return list;
        }
        if (c is DafnyMultiSet ms) {
            var list = new List<object?>(ms.Pairs.Count);
            foreach (var (k, cnt) in DafnyHashOrder(ms.Pairs, p => p.Key)) if (cnt > 0) list.Add(k);
            return list;
        }
        return Array.Empty<object?>();
    }
    public static IEnumerable<BigInteger> DafnyIntUp(BigInteger lo) {
        for (BigInteger i = lo; ; i++) yield return i;
    }
    public static IEnumerable<BigInteger> DafnyIntDown(BigInteger hi) {
        for (BigInteger i = hi; ; i--) yield return i;
    }
    public static IEnumerable<BigInteger> DafnyIntAll() {
        yield return BigInteger.Zero;
        for (BigInteger k = 1; ; k++) {
            yield return k;
            yield return -k;
        }
    }
    public static IEnumerable<object?> DafnyCharIter(bool unicode) {
        if (unicode) {
            for (int c = 0; c < 0xD800; c++) yield return new DafnyChar(c);
            for (int c = 0xE000; c < 0x110000; c++) yield return new DafnyChar(c);
        } else {
            for (int c = 0; c < 0x10000; c++) yield return new DafnyChar(c);
        }
    }
"#;
