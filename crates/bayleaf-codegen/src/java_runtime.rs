use crate::common::JAVA_RESERVED;
use crate::dast::{escape_string_lit, sanitize_ident};

const JAVA_OBJECT_MEMBERS: &[&str] = &[
    "equals",
    "hashCode",
    "toString",
    "getClass",
    "notify",
    "notifyAll",
    "wait",
    "clone",
    "finalize",
    "main",
];

pub fn java_ident(raw: &str) -> String {
    let s = sanitize_ident(raw, JAVA_RESERVED);
    if JAVA_OBJECT_MEMBERS.contains(&s.as_str()) {
        format!("d_{s}")
    } else {
        s
    }
}

pub fn clean_java_int_lit(s: &str) -> String {
    if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        let clean = hex.replace('_', "");
        return format!("new BigInteger(\"{clean}\", 16)");
    }
    let clean = s.replace('_', "");
    let stripped = clean.trim_start_matches('0');
    let digits = if stripped.is_empty() { "0" } else { stripped };
    digits.parse::<i64>().map_or_else(
        |_| format!("new BigInteger(\"{digits}\")"),
        |n| match n {
            0 => "BigInteger.ZERO".to_owned(),
            1 => "BigInteger.ONE".to_owned(),
            _ => format!("BigInteger.valueOf({n}L)"),
        },
    )
}

pub fn java_string_lit(s: &str, raw_units: Option<&[u16]>) -> String {
    raw_units.map_or_else(
        || format!("DafnyStr.fromString(\"{}\")", escape_string_lit(s, false)),
        |units| {
            let units: Vec<String> = units.iter().map(u16::to_string).collect();
            format!("DafnyStr.fromUnits(new int[]{{{}}})", units.join(", "))
        },
    )
}

pub const JAVA_PRELUDE: &str = r#"
    public static boolean _optimizeWrappers = true;
    public static boolean _unicodeChar = true;

    public interface IDafnyTyped {
        Set<String> _dafnyTypes();
    }

    @FunctionalInterface
    public interface DafnyThunk {
        Object get();
    }

    @FunctionalInterface
    public interface DafnyCall {
        Object apply(Object[] args);
    }

    public static final class DafnyPair {
        public final Object key;
        public final Object val;
        public DafnyPair(Object key, Object val) {
            this.key = key;
            this.val = val;
        }
    }

    public static final class DafnyChar {
        public final int code;
        public DafnyChar(int code) { this.code = code; }
        public DafnyChar(char c) { this.code = c; }
        public String val() {
            return code <= 0xFFFF ? String.valueOf((char) code) : new String(Character.toChars(code));
        }
        public DafnyChar add(DafnyChar other) { return new DafnyChar(code + other.code); }
        public DafnyChar sub(DafnyChar other) { return new DafnyChar(code - other.code); }
        @Override public boolean equals(Object obj) { return obj instanceof DafnyChar c && code == c.code; }
        @Override public int hashCode() { return code; }
        @Override public String toString() { return "'" + escapeChar(val()) + "'"; }
        public static String escapeChar(String c) {
            return switch (c) {
                case "\0" -> "\\0";
                case "\t" -> "\\t";
                case "\n" -> "\\n";
                case "\r" -> "\\r";
                case "\\" -> "\\\\";
                case "\"" -> "\\\"";
                case "'" -> "\\'";
                default -> c;
            };
        }
    }

    public static final class DafnyStr {
        public final int[] codes;
        public DafnyStr(int[] codes) { this.codes = codes; }
        public static DafnyStr fromString(String s) {
            if (!_unicodeChar) {
                int[] arr = new int[s.length()];
                for (int i = 0; i < s.length(); i++) arr[i] = s.charAt(i);
                return new DafnyStr(arr);
            }
            int[] arr = s.codePoints().toArray();
            return new DafnyStr(arr);
        }
        public static DafnyStr fromUnits(int[] units) { return new DafnyStr(units); }
        public static DafnyStr fromSeq(List<Object> elems) {
            int[] arr = new int[elems.size()];
            for (int i = 0; i < elems.size(); i++) arr[i] = DafnyCharCode(elems.get(i));
            return new DafnyStr(arr);
        }
        public int length() { return codes.length; }
        public DafnyChar at(int idx) { return new DafnyChar(codes[idx]); }
        public DafnyStr slice(java.lang.Integer lo, java.lang.Integer hi) {
            int s = lo == null ? 0 : java.lang.Math.max(0, lo.intValue());
            int e = hi == null ? codes.length : java.lang.Math.min(codes.length, hi.intValue());
            if (e < s) e = s;
            int[] arr = Arrays.copyOfRange(codes, s, e);
            return new DafnyStr(arr);
        }
        public DafnyStr update(int idx, DafnyChar val) {
            int[] arr = codes.clone();
            arr[idx] = val.code;
            return new DafnyStr(arr);
        }
        public DafnyStr concat(DafnyStr other) {
            int[] arr = new int[codes.length + other.codes.length];
            System.arraycopy(codes, 0, arr, 0, codes.length);
            System.arraycopy(other.codes, 0, arr, codes.length, other.codes.length);
            return new DafnyStr(arr);
        }
        public boolean contains(DafnyChar c) {
            for (int code : codes) if (code == c.code) return true;
            return false;
        }
        public boolean prefix(DafnyStr other, boolean strict) {
            if (strict ? codes.length >= other.codes.length : codes.length > other.codes.length) return false;
            for (int i = 0; i < codes.length; i++) if (codes[i] != other.codes[i]) return false;
            return true;
        }
        public String rawString() {
            StringBuilder sb = new StringBuilder(codes.length);
            for (int c : codes) {
                if (c <= 0xFFFF) sb.append((char) c);
                else sb.appendCodePoint(c);
            }
            return sb.toString();
        }
        public String seqString() {
            StringBuilder sb = new StringBuilder("[");
            for (int i = 0; i < codes.length; i++) {
                if (i > 0) sb.append(", ");
                sb.append(new DafnyChar(codes[i]).toString());
            }
            return sb.append("]").toString();
        }
        public String escapedString() {
            StringBuilder sb = new StringBuilder("\"");
            for (int c : codes) {
                String ch = c <= 0xFFFF ? String.valueOf((char) c) : new String(Character.toChars(c));
                sb.append(DafnyChar.escapeChar(ch));
            }
            return sb.append('"').toString();
        }
        @Override public boolean equals(Object obj) { return DafnyEq(this, obj); }
        @Override public int hashCode() {
            int h = 1;
            for (int c : codes) h = 31 * h + c;
            return h;
        }
        @Override public String toString() { return rawString(); }
    }

    // A value of a native type. Java's types have a sign, and Dafny prints the value with that
    // sign if it does not know the type, for example in a collection.
    public static final class DafnyUnsigned {
        public final BigInteger value;
        private final long bits;
        private final int width;
        private DafnyUnsigned(BigInteger value, int width) {
            this.value = value;
            this.width = width;
            this.bits = switch (width) {
                case 8 -> value.byteValue();
                case 16 -> value.shortValue();
                case 32 -> value.intValue();
                default -> value.longValue();
            };
        }
        public static Object of(Object v, int width) {
            v = DafnyForce(v);
            return v instanceof DafnyUnsigned u && u.width == width ? u : new DafnyUnsigned(DafnyInt(v), width);
        }
        @Override public boolean equals(Object obj) { return DafnyEq(this, obj); }
        @Override public int hashCode() { return width == 64 ? Long.hashCode(bits) : (int) bits; }
        @Override public String toString() { return Long.toString(bits); }
    }

    public static final class DafnyReal {
        public final BigInteger num;
        public final BigInteger den;
        public DafnyReal(BigInteger num, BigInteger den) {
            if (den.signum() < 0) { num = num.negate(); den = den.negate(); }
            this.num = num;
            this.den = den;
        }
        public static DafnyReal fromStr(String s) {
            s = s.replace("_", "");
            boolean neg = s.startsWith("-");
            if (neg) s = s.substring(1);
            int dot = s.indexOf('.');
            String ip = dot >= 0 ? s.substring(0, dot) : s;
            String fp = dot >= 0 ? s.substring(dot + 1).replaceFirst("0+$", "") : "";
            BigInteger num = new BigInteger((ip.isEmpty() ? "0" : ip) + fp);
            if (neg && num.signum() != 0) num = num.negate();
            BigInteger den = BigInteger.TEN.pow(fp.length());
            return new DafnyReal(num, den);
        }
        public static DafnyReal fromF64(double v) {
            long bits = Double.doubleToRawLongBits(v);
            boolean neg = (bits >>> 63) != 0;
            int expBits = (int) ((bits >>> 52) & 0x7ffL);
            long frac = bits & ((1L << 52) - 1L);
            long mant = expBits == 0 ? frac : ((1L << 52) | frac);
            int exp = expBits == 0 ? -1074 : expBits - 1023 - 52;
            if (mant == 0) return new DafnyReal(BigInteger.ZERO, BigInteger.ONE);
            while ((mant & 1L) == 0 && exp < 0) { mant >>>= 1; exp++; }
            BigInteger m = BigInteger.valueOf(neg ? -mant : mant);
            return exp >= 0 ? new DafnyReal(m.shiftLeft(exp), BigInteger.ONE) : new DafnyReal(m, BigInteger.ONE.shiftLeft(-exp));
        }
        private static double ratToFp(BigInteger num, BigInteger den, int prec, int emax, int minSub) {
            if (num.signum() == 0) return 0.0;
            boolean neg = num.signum() < 0;
            BigInteger a = num.abs();
            BigInteger b = den.abs();
            int e = a.bitLength() - b.bitLength();
            boolean ok = e >= 0 ? a.compareTo(b.shiftLeft(e)) >= 0 : a.shiftLeft(-e).compareTo(b) >= 0;
            if (!ok) e--;
            if (e > emax) return neg ? Double.NEGATIVE_INFINITY : Double.POSITIVE_INFINITY;
            if (e < minSub - 1) return neg ? -0.0 : 0.0;
            int shift = Math.max(e - (prec - 1), minSub);
            BigInteger numS = shift >= 0 ? a : a.shiftLeft(-shift);
            BigInteger denS = shift >= 0 ? b.shiftLeft(shift) : b;
            BigInteger[] qr = numS.divideAndRemainder(denS);
            BigInteger q = qr[0];
            BigInteger twice = qr[1].shiftLeft(1);
            int cmp = twice.compareTo(denS);
            if (cmp > 0 || (cmp == 0 && q.testBit(0))) q = q.add(BigInteger.ONE);
            double mag = shift < -1022
                ? Double.longBitsToDouble(q.longValue())
                : q.doubleValue() * Double.longBitsToDouble(((long) (shift + 1023)) << 52);
            return neg ? -mag : mag;
        }
        public double toF64() { return ratToFp(num, den, 53, 1023, -1074); }
        public float toF32() { return (float) ratToFp(num, den, 24, 127, -149); }
        // Uses the least common denominator and does not reduce the result, as Dafny does.
        public DafnyReal add(DafnyReal b) {
            if (num.signum() == 0) return b;
            if (b.num.signum() == 0) return this;
            BigInteger gcd = den.gcd(b.den);
            BigInteger yy = b.den.divide(gcd);
            return new DafnyReal(num.multiply(yy).add(b.num.multiply(den.divide(gcd))), den.multiply(yy));
        }
        public DafnyReal sub(DafnyReal b) { return add(new DafnyReal(b.num.negate(), b.den)); }
        public DafnyReal mul(DafnyReal b) { return new DafnyReal(num.multiply(b.num), den.multiply(b.den)); }
        public DafnyReal div(DafnyReal b) { return new DafnyReal(num.multiply(b.den), den.multiply(b.num)); }
        public DafnyReal neg() { return new DafnyReal(num.negate(), den); }
        public BigInteger floor() {
            BigInteger[] qr = num.divideAndRemainder(den);
            return (num.signum() < 0 && qr[1].signum() != 0) ? qr[0].subtract(BigInteger.ONE) : qr[0];
        }
        public int cmp(DafnyReal b) {
            return num.multiply(b.den).compareTo(b.num.multiply(den));
        }
        @Override public boolean equals(Object obj) { return obj instanceof DafnyReal r && cmp(r) == 0; }
        @Override public int hashCode() { return num.hashCode() + 29 * den.hashCode(); }
        @Override public String toString() {
            if (num.signum() == 0) return "0.0";
            if (den.equals(BigInteger.ONE)) return num.toString() + ".0";
            BigInteger d = den;
            BigInteger two = BigInteger.valueOf(2);
            BigInteger five = BigInteger.valueOf(5);
            int p2 = 0, p5 = 0;
            while (d.remainder(two).signum() == 0) { d = d.divide(two); p2++; }
            while (d.remainder(five).signum() == 0) { d = d.divide(five); p5++; }
            if (!d.equals(BigInteger.ONE)) return "(" + num.toString() + ".0 / " + den.toString() + ".0)";
            int k = java.lang.Math.max(p2, p5);
            BigInteger scaled = num.multiply(two.pow(k - p2)).multiply(five.pow(k - p5));
            boolean neg = scaled.signum() < 0;
            if (neg) scaled = scaled.negate();
            String digits = scaled.toString();
            while (digits.length() < k + 1) digits = "0" + digits;
            int cut = digits.length() - k;
            return (neg ? "-" : "") + digits.substring(0, cut) + "." + digits.substring(cut);
        }
    }

    public static final class DafnyLazy {
        private final DafnyThunk fn;
        private Object memo;
        private boolean done;
        public DafnyLazy(DafnyThunk fn) { this.fn = fn; }
        public Object value() {
            if (!done) { memo = fn.get(); done = true; }
            return memo;
        }
    }

    public static Object DafnyForce(Object v) {
        while (v instanceof DafnyLazy l) v = l.value();
        return v;
    }

    public static final class DafnyArray {
        public final Object[] data;
        public final int[] dims;
        public DafnyArray(Object[] data, int[] dims) { this.data = data; this.dims = dims; }
        public static DafnyArray empty(int... dims) { return new DafnyArray(new Object[0], dims); }
        public BigInteger length(int dim) { return BigInteger.valueOf(dim < dims.length ? dims[dim] : 0); }
        private int flatIndex(Object... idxs) {
            int pos = 0;
            for (int d = 0; d < idxs.length; d++) {
                pos = pos * dims[d] + DafnyInt(idxs[d]).intValueExact();
            }
            return pos;
        }
        public Object get(Object... idxs) { return data[flatIndex(idxs)]; }
        public void set(Object val, Object... idxs) { data[flatIndex(idxs)] = val; }
        public Object slice(Object loObj, Object hiObj, boolean isCharSeq) {
            int lo = loObj == null ? 0 : java.lang.Math.max(0, java.lang.Math.min(data.length, DafnyInt(loObj).intValueExact()));
            int hi = hiObj == null ? data.length : java.lang.Math.max(lo, java.lang.Math.min(data.length, DafnyInt(hiObj).intValueExact()));
            if (isCharSeq) {
                int[] arr = new int[hi - lo];
                for (int i = lo; i < hi; i++) arr[i - lo] = DafnyCharCode(data[i]);
                return DafnyStr.fromUnits(arr);
            }
            ArrayList<Object> list = new ArrayList<>(hi - lo);
            for (int i = lo; i < hi; i++) list.add(data[i]);
            return new DafnySeq(list);
        }
    }

    public static final class DafnySeq {
        public final List<Object> elems;
        public DafnySeq(List<Object> elems) { this.elems = elems; }
        public static DafnySeq fromArray(Object[] arr) { return new DafnySeq(new ArrayList<>(Arrays.asList(arr))); }
        public static DafnySeq fromItems(Object... arr) { return new DafnySeq(new ArrayList<>(Arrays.asList(arr))); }
        public int count() { return elems.size(); }
        public Object at(int idx) { return elems.get(idx); }
        public DafnySeq slice(java.lang.Integer lo, java.lang.Integer hi) {
            int s = lo == null ? 0 : java.lang.Math.max(0, lo.intValue());
            int e = hi == null ? elems.size() : java.lang.Math.min(elems.size(), hi.intValue());
            if (e < s) e = s;
            ArrayList<Object> res = new ArrayList<>(e - s);
            for (int i = s; i < e; i++) res.add(elems.get(i));
            return new DafnySeq(res);
        }
        public DafnySeq update(int idx, Object val) {
            ArrayList<Object> res = new ArrayList<>(elems);
            res.set(idx, val);
            return new DafnySeq(res);
        }
        public DafnySeq concat(DafnySeq other) {
            ArrayList<Object> res = new ArrayList<>(elems.size() + other.elems.size());
            res.addAll(elems);
            res.addAll(other.elems);
            return new DafnySeq(res);
        }
        public boolean contains(Object x) {
            for (Object e : elems) if (DafnyEq(e, x)) return true;
            return false;
        }
        public boolean prefix(DafnySeq other, boolean strict) {
            if (strict ? elems.size() >= other.elems.size() : elems.size() > other.elems.size()) return false;
            for (int i = 0; i < elems.size(); i++) if (!DafnyEq(elems.get(i), other.elems.get(i))) return false;
            return true;
        }
        @Override public boolean equals(Object obj) { return DafnyEq(this, obj); }
        @Override public int hashCode() { 
            int h = 1;
            for (Object e : elems) h = 31 * h + DafnyHash(e);
            return h;
        }
        @Override public String toString() { return DafnyToString(this); }
    }

    private static int DafnyKeyHash(Object v) {
        v = DafnyForce(v);
        if (v == null) return 0;
        if (v instanceof Float || v instanceof Double) {
            double d = ((Number) v).doubleValue();
            if (d == 0.0) d = 0.0;
            return Double.hashCode(d);
        }
        if (v instanceof BigInteger || v instanceof java.lang.Integer || v instanceof Long || v instanceof DafnyUnsigned) {
            return DafnyInt(v).hashCode();
        }
        if (v instanceof DafnyReal r) {
            return 31 * r.num.hashCode() + r.den.hashCode();
        }
        if (v instanceof DafnyStr s) {
            int h = 1;
            for (int c : s.codes) h = 31 * h + DafnyHash(new DafnyChar(c));
            return h;
        }
        if (v instanceof DafnySeq q) {
            int h = 1;
            for (Object e : q.elems) h = 31 * h + DafnyKeyHash(e);
            return h;
        }
        if (v instanceof DafnyTuple t) {
            int h = 1;
            for (Object e : t.elems) h = 31 * h + DafnyKeyHash(e);
            return h;
        }
        if (v instanceof DafnyDt d) {
            if (d._isCo()) return 0;
            Object[] vals = d._fieldValues();
            if (d._unwrapped() && vals.length == 1) return DafnyKeyHash(vals[0]);
            long hash = 5381;
            hash = ((hash << 5) + hash) + d._tagIndex();
            for (Object f : vals) hash = ((hash << 5) + hash) + DafnyKeyHash(f);
            return (int) hash;
        }
        if (v instanceof DafnySet s) {
            int h = 0;
            for (Object e : s.elems) h += DafnyKeyHash(e);
            return h;
        }
        if (v instanceof DafnyMultiSet ms) {
            int h = 0;
            for (DafnyPair p : ms.pairs) h += DafnyKeyHash(p.key) ^ DafnyKeyHash(p.val);
            return h;
        }
        if (v instanceof DafnyMap m) {
            int h = 0;
            for (DafnyPair p : m.entries) h += DafnyKeyHash(p.key) ^ DafnyKeyHash(p.val);
            return h;
        }
        return DafnyHash(v);
    }

    private static final class DafnyKeyBox {
        final Object val;
        final int hash;
        DafnyKeyBox(Object val) {
            Object f = DafnyForce(val);
            this.val = f;
            this.hash = DafnyKeyHash(f);
        }
        @Override public int hashCode() { return hash; }
        @Override public boolean equals(Object obj) {
            return obj instanceof DafnyKeyBox && DafnyKeyEq(val, ((DafnyKeyBox) obj).val);
        }
    }

    public static final class DafnySet {
        public final List<Object> elems;
        private java.util.HashSet<DafnyKeyBox> index;
        private java.util.HashSet<DafnyKeyBox> ensureIndex() {
            if (index != null) return index;
            java.util.HashSet<DafnyKeyBox> hs = new java.util.HashSet<>(Math.max(16, elems.size() * 2));
            for (Object e : elems) hs.add(new DafnyKeyBox(e));
            index = hs;
            return hs;
        }
        public DafnySet() { this.elems = new ArrayList<>(); }
        public DafnySet(Iterable<Object> items) {
            this.elems = new ArrayList<>();
            java.util.HashSet<DafnyKeyBox> seen = new java.util.HashSet<>();
            for (Object item : items) {
                if (seen.add(new DafnyKeyBox(item))) elems.add(item);
            }
            if (elems.size() >= 16) this.index = seen;
        }
        // Takes ownership of a fresh list that has no duplicates under DafnyEq.
        private DafnySet(ArrayList<Object> unique, java.util.HashSet<DafnyKeyBox> index) {
            this.elems = unique;
            this.index = index;
        }
        static DafnySet ofUnique(ArrayList<Object> unique) { return new DafnySet(unique, null); }
        public static DafnySet fromItems(Object... items) { return new DafnySet(Arrays.asList(items)); }
        public int count() { return elems.size(); }
        public boolean contains(Object x) {
            if (elems.size() >= 16 || index != null) return ensureIndex().contains(new DafnyKeyBox(x));
            for (Object e : elems) if (DafnyKeyEq(e, x)) return true;
            return false;
        }
        public DafnySet union(DafnySet other) {
            ArrayList<Object> res = new ArrayList<>(elems);
            if (elems.size() + other.elems.size() >= 16) {
                java.util.HashSet<DafnyKeyBox> seen = new java.util.HashSet<>(ensureIndex());
                for (Object e : other.elems) if (seen.add(new DafnyKeyBox(e))) res.add(e);
                return new DafnySet(res, seen);
            }
            for (Object e : other.elems) if (!contains(e)) res.add(e);
            return ofUnique(res);
        }
        public DafnySet inter(DafnySet other) {
            ArrayList<Object> res = new ArrayList<>();
            for (Object e : elems) if (other.contains(e)) res.add(e);
            return ofUnique(res);
        }
        public DafnySet diff(DafnySet other) {
            ArrayList<Object> res = new ArrayList<>();
            for (Object e : elems) if (!other.contains(e)) res.add(e);
            return ofUnique(res);
        }
        public boolean isSubset(DafnySet other, boolean strict) {
            if (strict ? elems.size() >= other.elems.size() : elems.size() > other.elems.size()) return false;
            for (Object e : elems) if (!other.contains(e)) return false;
            return true;
        }
        public boolean isDisjoint(DafnySet other) {
            for (Object e : elems) if (other.contains(e)) return false;
            return true;
        }
        public Iterable<Object> subsets(boolean strict) {
            BigInteger lim = BigInteger.ONE.shiftLeft(elems.size());
            BigInteger end = strict ? lim.subtract(BigInteger.ONE) : lim;
            return () -> new java.util.Iterator<Object>() {
                BigInteger mask = BigInteger.ZERO;
                @Override public boolean hasNext() { return mask.compareTo(end) < 0; }
                @Override public Object next() {
                    ArrayList<Object> sub = new ArrayList<>();
                    for (int i = 0; i < elems.size(); i++) {
                        if (mask.testBit(i)) sub.add(elems.get(i));
                    }
                    mask = mask.add(BigInteger.ONE);
                    return ofUnique(sub);
                }
            };
        }
        @Override public boolean equals(Object obj) { return DafnyEq(this, obj); }
        @Override public int hashCode() { 
            int h = 0;
            for (Object e : elems) h += DafnyHash(e);
            return h;
        }
        @Override public String toString() { return DafnyToString(this); }
    }

    public static final class DafnyMultiSet {
        public final List<DafnyPair> pairs;
        private java.util.HashMap<DafnyKeyBox, Integer> index;
        private java.util.HashMap<DafnyKeyBox, Integer> ensureIndex() {
            if (index != null) return index;
            java.util.HashMap<DafnyKeyBox, Integer> map = new java.util.HashMap<>(Math.max(16, pairs.size() * 2));
            for (int i = 0; i < pairs.size(); i++) map.put(new DafnyKeyBox(pairs.get(i).key), i);
            index = map;
            return map;
        }
        public DafnyMultiSet() { this.pairs = new ArrayList<>(); }
        public DafnyMultiSet(Iterable<DafnyPair> items) {
            this.pairs = new ArrayList<>();
            java.util.HashMap<DafnyKeyBox, Integer> map = new java.util.HashMap<>();
            for (DafnyPair p : items) {
                BigInteger c = (BigInteger) p.val;
                if (c.signum() <= 0) continue;
                DafnyKeyBox kb = new DafnyKeyBox(p.key);
                Integer idx = map.get(kb);
                if (idx != null) {
                    DafnyPair old = pairs.get(idx);
                    pairs.set(idx, new DafnyPair(old.key, ((BigInteger) old.val).add(c)));
                } else {
                    map.put(kb, pairs.size());
                    pairs.add(new DafnyPair(p.key, c));
                }
            }
            if (pairs.size() >= 16) this.index = map;
        }
        // Takes ownership of a fresh list with unique keys and positive counts.
        private DafnyMultiSet(ArrayList<DafnyPair> unique, java.util.HashMap<DafnyKeyBox, Integer> index) {
            this.pairs = unique;
            this.index = index;
        }
        private static DafnyMultiSet ofUnique(ArrayList<DafnyPair> unique) { return new DafnyMultiSet(unique, null); }
        public static DafnyMultiSet fromItems(Object... items) { return fromIter(Arrays.asList(items)); }
        public static DafnyMultiSet fromIter(Iterable<Object> items) {
            ArrayList<DafnyPair> ps = new ArrayList<>();
            for (Object x : items) ps.add(new DafnyPair(x, BigInteger.ONE));
            return new DafnyMultiSet(ps);
        }
        public BigInteger countOf(Object k) {
            if (pairs.size() >= 16 || index != null) {
                Integer idx = ensureIndex().get(new DafnyKeyBox(k));
                return idx != null ? (BigInteger) pairs.get(idx).val : BigInteger.ZERO;
            }
            for (DafnyPair p : pairs) if (DafnyKeyEq(p.key, k)) return (BigInteger) p.val;
            return BigInteger.ZERO;
        }
        public BigInteger totalCount() {
            BigInteger s = BigInteger.ZERO;
            for (DafnyPair p : pairs) s = s.add((BigInteger) p.val);
            return s;
        }
        public DafnyMultiSet update(Object k, BigInteger n) {
            ArrayList<DafnyPair> ps = new ArrayList<>();
            for (DafnyPair p : pairs) if (!DafnyKeyEq(p.key, k)) ps.add(p);
            if (n.signum() > 0) ps.add(new DafnyPair(k, n));
            return ofUnique(ps);
        }
        public DafnyMultiSet union(DafnyMultiSet other) {
            ArrayList<DafnyPair> ps = new ArrayList<>(pairs);
            java.util.HashMap<DafnyKeyBox, Integer> map = new java.util.HashMap<>(Math.max(16, (ps.size() + other.pairs.size()) * 2));
            for (int i = 0; i < ps.size(); i++) map.put(new DafnyKeyBox(ps.get(i).key), i);
            for (DafnyPair p : other.pairs) {
                DafnyKeyBox kb = new DafnyKeyBox(p.key);
                Integer idx = map.get(kb);
                BigInteger c = (BigInteger) p.val;
                if (idx != null) {
                    DafnyPair old = ps.get(idx);
                    ps.set(idx, new DafnyPair(old.key, ((BigInteger) old.val).add(c)));
                } else {
                    map.put(kb, ps.size());
                    ps.add(new DafnyPair(p.key, c));
                }
            }
            return new DafnyMultiSet(ps, ps.size() >= 16 ? map : null);
        }
        public DafnyMultiSet diff(DafnyMultiSet other) {
            ArrayList<DafnyPair> ps = new ArrayList<>();
            for (DafnyPair p : pairs) {
                BigInteger c = ((BigInteger) p.val).subtract(other.countOf(p.key));
                if (c.signum() > 0) ps.add(new DafnyPair(p.key, c));
            }
            return ofUnique(ps);
        }
        public DafnyMultiSet inter(DafnyMultiSet other) {
            ArrayList<DafnyPair> ps = new ArrayList<>();
            for (DafnyPair p : pairs) {
                BigInteger c = ((BigInteger) p.val).min(other.countOf(p.key));
                if (c.signum() > 0) ps.add(new DafnyPair(p.key, c));
            }
            return ofUnique(ps);
        }
        public boolean isSubset(DafnyMultiSet other, boolean strict) {
            for (DafnyPair p : pairs) {
                if (((BigInteger) p.val).compareTo(other.countOf(p.key)) > 0) return false;
            }
            return !strict || totalCount().compareTo(other.totalCount()) < 0;
        }
        public boolean isDisjoint(DafnyMultiSet other) {
            for (DafnyPair p : pairs) if (other.countOf(p.key).signum() > 0) return false;
            return true;
        }
        @Override public boolean equals(Object obj) { return DafnyEq(this, obj); }
        @Override public int hashCode() { return DafnyHashPairs(pairs); }
        @Override public String toString() { return DafnyToString(this); }
    }

    public static final class DafnyMap {
        public final List<DafnyPair> entries;
        private java.util.HashMap<DafnyKeyBox, Integer> index;
        private java.util.HashMap<DafnyKeyBox, Integer> ensureIndex() {
            if (index != null) return index;
            java.util.HashMap<DafnyKeyBox, Integer> map = new java.util.HashMap<>(Math.max(16, entries.size() * 2));
            for (int i = 0; i < entries.size(); i++) map.put(new DafnyKeyBox(entries.get(i).key), i);
            index = map;
            return map;
        }
        public DafnyMap() { this.entries = new ArrayList<>(); }
        public DafnyMap(Iterable<DafnyPair> items) {
            this.entries = new ArrayList<>();
            java.util.HashMap<DafnyKeyBox, Integer> map = new java.util.HashMap<>();
            for (DafnyPair p : items) {
                DafnyKeyBox kb = new DafnyKeyBox(p.key);
                Integer idx = map.get(kb);
                if (idx != null) {
                    entries.set(idx, new DafnyPair(p.key, p.val));
                } else {
                    map.put(kb, entries.size());
                    entries.add(new DafnyPair(p.key, p.val));
                }
            }
            if (entries.size() >= 16) this.index = map;
        }
        // Takes ownership of a fresh list with unique keys.
        private DafnyMap(ArrayList<DafnyPair> unique, java.util.HashMap<DafnyKeyBox, Integer> index) {
            this.entries = unique;
            this.index = index;
        }
        private static DafnyMap ofUnique(ArrayList<DafnyPair> unique) { return new DafnyMap(unique, null); }
        public static DafnyMap fromPairs(DafnyPair... pairs) { return new DafnyMap(Arrays.asList(pairs)); }
        public int count() { return entries.size(); }
        public boolean contains(Object k) {
            if (entries.size() >= 16 || index != null) return ensureIndex().containsKey(new DafnyKeyBox(k));
            for (DafnyPair p : entries) if (DafnyKeyEq(p.key, k)) return true;
            return false;
        }
        public Object get(Object k) {
            if (entries.size() >= 16 || index != null) {
                Integer idx = ensureIndex().get(new DafnyKeyBox(k));
                if (idx != null) return entries.get(idx).val;
                throw new RuntimeException("key not found in map");
            }
            for (DafnyPair p : entries) if (DafnyKeyEq(p.key, k)) return p.val;
            throw new RuntimeException("key not found in map");
        }
        public DafnyMap update(Object k, Object v) {
            ArrayList<DafnyPair> es = new ArrayList<>(entries);
            if (entries.size() >= 16 || index != null) {
                java.util.HashMap<DafnyKeyBox, Integer> map = new java.util.HashMap<>(ensureIndex());
                DafnyKeyBox kb = new DafnyKeyBox(k);
                Integer idx = map.get(kb);
                if (idx != null) {
                    es.set(idx, new DafnyPair(k, v));
                } else {
                    map.put(kb, es.size());
                    es.add(new DafnyPair(k, v));
                }
                return new DafnyMap(es, map);
            }
            for (int i = 0; i < es.size(); i++) {
                if (DafnyKeyEq(es.get(i).key, k)) {
                    es.set(i, new DafnyPair(k, v));
                    return ofUnique(es);
                }
            }
            es.add(new DafnyPair(k, v));
            return ofUnique(es);
        }
        public DafnyMap union(DafnyMap other) {
            ArrayList<DafnyPair> es = new ArrayList<>(entries);
            java.util.HashMap<DafnyKeyBox, Integer> map = new java.util.HashMap<>(Math.max(16, (es.size() + other.entries.size()) * 2));
            for (int i = 0; i < es.size(); i++) map.put(new DafnyKeyBox(es.get(i).key), i);
            for (DafnyPair p : other.entries) {
                DafnyKeyBox kb = new DafnyKeyBox(p.key);
                Integer idx = map.get(kb);
                if (idx != null) {
                    es.set(idx, new DafnyPair(p.key, p.val));
                } else {
                    map.put(kb, es.size());
                    es.add(new DafnyPair(p.key, p.val));
                }
            }
            return new DafnyMap(es, es.size() >= 16 ? map : null);
        }
        public DafnyMap diff(DafnySet keys) {
            ArrayList<DafnyPair> es = new ArrayList<>();
            for (DafnyPair p : entries) if (!keys.contains(p.key)) es.add(p);
            return ofUnique(es);
        }
        public DafnySet keys() {
            ArrayList<Object> ks = new ArrayList<>(entries.size());
            for (DafnyPair p : entries) ks.add(p.key);
            return DafnySet.ofUnique(ks);
        }
        public DafnySet values() {
            ArrayList<Object> vs = new ArrayList<>(entries.size());
            for (DafnyPair p : entries) vs.add(p.val);
            return new DafnySet(vs);
        }
        public DafnySet items() {
            ArrayList<Object> its = new ArrayList<>(entries.size());
            for (DafnyPair p : entries) its.add(new DafnyTuple(p.key, p.val));
            return DafnySet.ofUnique(its);
        }
        @Override public boolean equals(Object obj) { return DafnyEq(this, obj); }
        @Override public int hashCode() { return DafnyHashPairs(entries); }
        @Override public String toString() { return DafnyToString(this); }
    }

    public static final class DafnyTuple {
        public final Object[] elems;
        public DafnyTuple(Object... elems) { this.elems = elems; }
        @Override public boolean equals(Object obj) {
            if (!(obj instanceof DafnyTuple other) || elems.length != other.elems.length) return false;
            for (int i = 0; i < elems.length; i++) if (!DafnyEq(elems[i], other.elems[i])) return false;
            return true;
        }
        @Override public int hashCode() { return DafnyHashFields(0, elems); }
        @Override public String toString() { return DafnyToString(this); }
    }

    public static final class DafnyFn {
        public final DafnyCall call;
        public DafnyFn(DafnyCall call) { this.call = call; }
        public Object apply(Object... args) { return call.apply(args); }
        @Override public String toString() { return "Function"; }
    }

    public abstract static class DafnyDt implements IDafnyTyped {
        public abstract String _dafnyDt();
        public abstract String _tag();
        public abstract int _tagIndex();
        public abstract String _display();
        public abstract boolean _unwrapped();
        public abstract boolean _isCo();
        public abstract Set<String> _strFields();
        public abstract String[] _fieldNames();
        public abstract Object[] _fieldValues();
        public abstract DafnyDt _dafnyUpdate(DafnyPair... updates);
        @Override public boolean equals(Object obj) { return DafnyEq(this, obj); }
        @Override public int hashCode() { 
            // The fields of a codatatype can be infinite.
            if (_isCo()) return 0;
            Object[] vals = _fieldValues();
            return _unwrapped() && vals.length == 1 ? DafnyHash(vals[0]) : DafnyHashFields(_tagIndex(), vals);
        }
        @Override public String toString() { return DafnyToString(this); }
    }

    public static boolean DafnyBool(Object v) {
        return (Boolean) DafnyForce(v);
    }
    public static BigInteger DafnyInt(Object v) {
        v = DafnyForce(v);
        if (v instanceof BigInteger bi) return bi;
        if (v instanceof DafnyUnsigned u) return u.value;
        if (v instanceof java.lang.Integer i) return BigInteger.valueOf(i);
        if (v instanceof Long l) return BigInteger.valueOf(l);
        if (v instanceof DafnyChar c) return BigInteger.valueOf(c.code);
        throw new ClassCastException("Expected BigInteger, got " + (v == null ? "null" : v.getClass().getSimpleName()));
    }
    public static int DafnyCharCode(Object v) {
        v = DafnyForce(v);
        if (v instanceof DafnyChar c) return c.code;
        if (v instanceof Character ch) return ch;
        return DafnyInt(v).intValueExact();
    }
    public static DafnyReal DafnyAsReal(Object v) {
        v = DafnyForce(v);
        if (v instanceof DafnyReal r) return r;
        return new DafnyReal(DafnyInt(v), BigInteger.ONE);
    }
    public static DafnyStr DafnyAsStr(Object v) {
        v = DafnyForce(v);
        if (v instanceof DafnyStr s) return s;
        if (v instanceof DafnySeq q) return DafnyStr.fromSeq(q.elems);
        if (v instanceof String st) return DafnyStr.fromString(st);
        throw new ClassCastException("Expected DafnyStr");
    }

    // Dafny's sets and maps use the hash code first, and equal reals can have different ones: 1.0 is
    // not 2.0 / 2.0 there.
    static boolean DafnyKeyEq(Object a, Object b) { return DafnyEq(a, b) && DafnySameReals(a, b); }
    private static boolean DafnySameReals(Object a, Object b) {
        a = DafnyForce(a);
        b = DafnyForce(b);
        if (a == b) return true;
        if (a instanceof DafnyReal ra && b instanceof DafnyReal rb) {
            return ra.num.equals(rb.num) && ra.den.equals(rb.den);
        }
        if (a instanceof DafnySeq qa && b instanceof DafnySeq qb) {
            for (int i = 0; i < qa.elems.size(); i++) if (!DafnySameReals(qa.elems.get(i), qb.elems.get(i))) return false;
        }
        if (a instanceof DafnyMap ma && b instanceof DafnyMap mb) {
            for (DafnyPair p : ma.entries) {
                boolean matched = false;
                for (DafnyPair q : mb.entries) {
                    if (DafnyEq(p.key, q.key)) {
                        if (!DafnySameReals(p.key, q.key) || !DafnySameReals(p.val, q.val)) return false;
                        matched = true;
                        break;
                    }
                }
                if (!matched) return false;
            }
        }
        if (a instanceof DafnySet sa && b instanceof DafnySet sb) {
            for (Object e : sa.elems) {
                boolean matched = false;
                for (Object f : sb.elems) {
                    if (DafnyKeyEq(e, f)) { matched = true; break; }
                }
                if (!matched) return false;
            }
        }
        if (a instanceof DafnyMultiSet msa && b instanceof DafnyMultiSet msb) {
            for (DafnyPair p : msa.pairs) {
                boolean matched = false;
                for (DafnyPair q : msb.pairs) {
                    if (DafnyKeyEq(p.key, q.key)) { matched = true; break; }
                }
                if (!matched) return false;
            }
        }
        if (a instanceof DafnyTuple ta && b instanceof DafnyTuple tb) return DafnySameReals(ta.elems, tb.elems);
        if (a instanceof DafnyDt da && b instanceof DafnyDt db) {
            return DafnySameReals(da._fieldValues(), db._fieldValues());
        }
        return true;
    }
    private static boolean DafnySameReals(Object[] a, Object[] b) {
        for (int i = 0; i < a.length; i++) if (!DafnySameReals(a[i], b[i])) return false;
        return true;
    }

    public static boolean DafnyEq(Object a, Object b) {
        if (a == b) return true;
        if (a instanceof BigInteger bia && b instanceof BigInteger bib) return bia.equals(bib);
        if (a instanceof Boolean baa && b instanceof Boolean bbb) return baa.booleanValue() == bbb.booleanValue();
        a = DafnyForce(a);
        b = DafnyForce(b);
        if (a instanceof DafnyUnsigned ua) a = ua.value;
        if (b instanceof DafnyUnsigned ub) b = ub.value;
        if (a == b) return true;
        if (a == null || b == null) return false;
        if (a instanceof DafnyArray || b instanceof DafnyArray) return false;
        if (a instanceof Boolean ba && b instanceof Boolean bb) return ba.booleanValue() == bb.booleanValue();
        if ((a instanceof Float || a instanceof Double) && (b instanceof Float || b instanceof Double)) {
            return ((Number) a).doubleValue() == ((Number) b).doubleValue();
        }
        if ((a instanceof BigInteger || a instanceof java.lang.Integer || a instanceof Long)
            && (b instanceof BigInteger || b instanceof java.lang.Integer || b instanceof Long)) {
            return DafnyInt(a).equals(DafnyInt(b));
        }
        if (a instanceof DafnyReal ra && b instanceof DafnyReal rb) return ra.cmp(rb) == 0;
        if (a instanceof DafnyChar ca && b instanceof DafnyChar cb) return ca.code == cb.code;
        if (a instanceof DafnyStr sa && b instanceof DafnyStr sb) {
            return Arrays.equals(sa.codes, sb.codes);
        }
        if (a instanceof DafnyStr sa2 && b instanceof DafnySeq qb2) {
            if (sa2.codes.length != qb2.elems.size()) return false;
            for (int i = 0; i < sa2.codes.length; i++) if (sa2.codes[i] != DafnyCharCode(qb2.elems.get(i))) return false;
            return true;
        }
        if (a instanceof DafnySeq qa2 && b instanceof DafnyStr sb2) return DafnyEq(sb2, qa2);
        if (a instanceof DafnySeq qa && b instanceof DafnySeq qb) {
            if (qa.elems.size() != qb.elems.size()) return false;
            for (int i = 0; i < qa.elems.size(); i++) if (!DafnyEq(qa.elems.get(i), qb.elems.get(i))) return false;
            return true;
        }
        if (a instanceof DafnyTuple ta && b instanceof DafnyTuple tb) return ta.equals(tb);
        if (a instanceof DafnySet sta && b instanceof DafnySet stb) {
            return sta.count() == stb.count() && sta.isSubset(stb, false);
        }
        if (a instanceof DafnyMultiSet msa && b instanceof DafnyMultiSet msb) {
            return msa.isSubset(msb, false) && msb.isSubset(msa, false);
        }
        if (a instanceof DafnyMap ma && b instanceof DafnyMap mb) {
            if (ma.count() != mb.count()) return false;
            for (DafnyPair p : ma.entries) {
                if (!mb.contains(p.key) || !DafnyEq(mb.get(p.key), p.val)) return false;
            }
            return true;
        }
        if (a instanceof DafnyDt da && b instanceof DafnyDt db) {
            if (!da._dafnyDt().equals(db._dafnyDt()) || !da._tag().equals(db._tag())) return false;
            Object[] va = da._fieldValues();
            Object[] vb = db._fieldValues();
            if (va.length != vb.length) return false;
            for (int i = 0; i < va.length; i++) if (!DafnyEq(va[i], vb[i])) return false;
            return true;
        }
        return false;
    }

    public static java.lang.Integer DafnyCmp(Object a, Object b) {
        if (a instanceof BigInteger bia && b instanceof BigInteger bib) return bia.compareTo(bib);
        if (a instanceof Boolean baa && b instanceof Boolean bbb) return Boolean.compare(baa, bbb);
        a = DafnyForce(a);
        b = DafnyForce(b);
        if (a instanceof DafnyUnsigned ua) a = ua.value;
        if (b instanceof DafnyUnsigned ub) b = ub.value;
        if (a instanceof Boolean ba && b instanceof Boolean bb) return Boolean.compare(ba, bb);
        if ((a instanceof BigInteger || a instanceof java.lang.Integer || a instanceof Long)
            && (b instanceof BigInteger || b instanceof java.lang.Integer || b instanceof Long)) {
            return DafnyInt(a).compareTo(DafnyInt(b));
        }
        if (a instanceof DafnyReal ra && b instanceof DafnyReal rb) return ra.cmp(rb);
        if (a instanceof DafnyChar ca && b instanceof DafnyChar cb) return java.lang.Integer.compare(ca.code, cb.code);
        if (a instanceof DafnyStr sa && b instanceof DafnyStr sb) {
            int n = java.lang.Math.min(sa.codes.length, sb.codes.length);
            for (int i = 0; i < n; i++) {
                int d = java.lang.Integer.compare(sa.codes[i], sb.codes[i]);
                if (d != 0) return d;
            }
            return java.lang.Integer.compare(sa.codes.length, sb.codes.length);
        }
        if (a instanceof DafnySeq qa && b instanceof DafnySeq qb) {
            int n = java.lang.Math.min(qa.elems.size(), qb.elems.size());
            for (int i = 0; i < n; i++) {
                java.lang.Integer d = DafnyCmp(qa.elems.get(i), qb.elems.get(i));
                if (d == null) return null;
                if (d != 0) return d;
            }
            return java.lang.Integer.compare(qa.elems.size(), qb.elems.size());
        }
        if (a instanceof DafnyTuple ta && b instanceof DafnyTuple tb) {
            int n = java.lang.Math.min(ta.elems.length, tb.elems.length);
            for (int i = 0; i < n; i++) {
                java.lang.Integer d = DafnyCmp(ta.elems[i], tb.elems[i]);
                if (d == null) return null;
                if (d != 0) return d;
            }
            return java.lang.Integer.compare(ta.elems.length, tb.elems.length);
        }
        return null;
    }

    public static boolean DafnyLess(Object a, Object b, boolean orEq) {
        a = DafnyForce(a);
        b = DafnyForce(b);
        if (a instanceof DafnySet sa && b instanceof DafnySet sb) return sa.isSubset(sb, !orEq);
        if (a instanceof DafnyMultiSet msa && b instanceof DafnyMultiSet msb) return msa.isSubset(msb, !orEq);
        if (a instanceof DafnyStr || a instanceof DafnySeq || b instanceof DafnyStr || b instanceof DafnySeq) {
            return DafnySeqPrefix(a, b, !orEq);
        }
        java.lang.Integer d = DafnyCmp(a, b);
        int dv = d == null ? 0 : d;
        return orEq ? dv <= 0 : dv < 0;
    }

    // The hash codes are those of Dafny's runtime, because they give the print order of
    // collections.
    public static int DafnyHash(Object v) {
        v = DafnyForce(v);
        return v == null ? 0 : v.hashCode();
    }
    public static int DafnyHashFields(int tagIndex, Object[] fields) {
        long hash = 5381;
        hash = ((hash << 5) + hash) + tagIndex;
        for (Object f : fields) hash = ((hash << 5) + hash) + DafnyHash(f);
        return (int) hash;
    }
    public static int DafnyHashPairs(List<DafnyPair> pairs) {
        int h = 0;
        for (DafnyPair p : pairs) h += DafnyHash(p.key) ^ DafnyHash(p.val);
        return h;
    }
    private record HashKey(int hash) {
        @Override public boolean equals(Object obj) { return this == obj; }
        @Override public int hashCode() { return hash; }
    }
    // The order of a java.util.HashMap whose keys are the keys of `items`.
    private static <T> ArrayList<T> DafnyHashOrder(List<T> items, java.util.function.Function<T, Object> key) {
        java.util.HashMap<HashKey, T> table = new java.util.HashMap<>();
        for (T item : items) table.put(new HashKey(DafnyHash(key.apply(item))), item);
        return new ArrayList<>(table.values());
    }

    // Without Unicode characters a sequence of characters prints as a string, as in Dafny.
    private static boolean DafnyIsText(DafnySeq q) {
        for (Object c : q.elems) if (!(c instanceof DafnyChar)) return false;
        return DafnyLen(q).signum() > 0;
    }

    public static String DafnyToString(Object v) {
        v = DafnyForce(v);
        if (v == null) return "null";
        if (v instanceof Boolean b) return b ? "true" : "false";
        if (v instanceof BigInteger bi) return bi.toString();
        if (v instanceof DafnyUnsigned u) return u.toString();
        if (v instanceof java.lang.Integer i) return i.toString();
        if (v instanceof Long l) return l.toString();
        if (v instanceof DafnyReal r) return r.toString();
        if (v instanceof DafnyChar c) return _unicodeChar ? c.toString() : c.val();
        if (v instanceof DafnyStr s) return _unicodeChar ? s.seqString() : s.rawString();
        if (!_unicodeChar && v instanceof DafnySeq q && DafnyIsText(q)) return DafnyStr.fromSeq(q.elems).rawString();
        if (v instanceof String st) return DafnyStr.fromString(st).seqString();
        if (v instanceof DafnySet ds) {
            ArrayList<Object> sorted = DafnyHashOrder(ds.elems, x -> x);
            StringBuilder sb = new StringBuilder("{");
            for (int k = 0; k < sorted.size(); k++) {
                if (k > 0) sb.append(", ");
                sb.append(DafnyToString(sorted.get(k)));
            }
            return sb.append("}").toString();
        }
        if (v instanceof DafnyMultiSet ms) {
            ArrayList<DafnyPair> sorted = DafnyHashOrder(ms.pairs, p -> p.key);
            StringBuilder sb = new StringBuilder("multiset{");
            boolean first = true;
            for (DafnyPair p : sorted) {
                String ks = DafnyToString(p.key);
                BigInteger cnt = (BigInteger) p.val;
                for (BigInteger j = BigInteger.ZERO; j.compareTo(cnt) < 0; j = j.add(BigInteger.ONE)) {
                    if (!first) sb.append(", ");
                    first = false;
                    sb.append(ks);
                }
            }
            return sb.append("}").toString();
        }
        if (v instanceof DafnyMap mp) {
            ArrayList<DafnyPair> sorted = DafnyHashOrder(mp.entries, p -> p.key);
            StringBuilder sb = new StringBuilder("map[");
            for (int k = 0; k < sorted.size(); k++) {
                if (k > 0) sb.append(", ");
                sb.append(DafnyToString(sorted.get(k).key)).append(" := ").append(DafnyToString(sorted.get(k).val));
            }
            return sb.append("]").toString();
        }
        if (v instanceof DafnyDt dt) {
            Object[] vals = dt._fieldValues();
            if (dt._unwrapped() && vals.length == 1) return DafnyToString(vals[0]);
            if (dt._isCo() || vals.length == 0) return dt._display();
            Set<String> strFields = dt._strFields();
            String[] fnames = dt._fieldNames();
            StringBuilder sb = new StringBuilder(dt._display()).append("(");
            for (int k = 0; k < vals.length; k++) {
                if (k > 0) sb.append(", ");
                sb.append(_unicodeChar && strFields.contains(fnames[k]) ? DafnyAsStr(vals[k]).escapedString() : DafnyToString(vals[k]));
            }
            return sb.append(")").toString();
        }
        if (v instanceof DafnyTuple tup) {
            if (tup.elems.length == 1) {
                return _optimizeWrappers ? DafnyToString(tup.elems[0]) : "(" + DafnyToString(tup.elems[0]) + ")";
            }
            StringBuilder sb = new StringBuilder("(");
            for (int k = 0; k < tup.elems.length; k++) {
                if (k > 0) sb.append(", ");
                sb.append(DafnyToString(tup.elems[k]));
            }
            return sb.append(")").toString();
        }
        if (v instanceof DafnySeq seq) {
            StringBuilder sb = new StringBuilder("[");
            for (int k = 0; k < seq.elems.size(); k++) {
                if (k > 0) sb.append(", ");
                sb.append(DafnyToString(seq.elems.get(k)));
            }
            return sb.append("]").toString();
        }
        if (v instanceof DafnyFn) return "Function";
        return v.toString();
    }

    // The value in each erased wrapper around `v`.
    static Object _dafnyUnwrap(Object v) {
        v = DafnyForce(v);
        while (v instanceof DafnyDt dt && dt._unwrapped()) {
            Object[] vals = dt._fieldValues();
            if (vals.length != 1) break;
            v = DafnyForce(vals[0]);
        }
        return v;
    }

    public static String DafnyStrRaw(Object v) {
        v = _dafnyUnwrap(v);
        if (v instanceof String st) return st;
        if (!_unicodeChar && v instanceof DafnyChar c) return c.val();
        return DafnyToString(v);
    }

    // The text of a string, as a Java string.
    public static Object DafnyPrintStr(Object v) {
        v = _dafnyUnwrap(v);
        if (v instanceof DafnySeq q) v = DafnyStr.fromSeq(q.elems);
        return v instanceof DafnyStr s ? s.rawString() : v;
    }

    public static void DafnyPrint(Object... args) {
        for (Object a : args) System.out.print(DafnyStrRaw(a));
    }

    public static Object DafnyAdd(Object a, Object b) {
        if (a instanceof BigInteger bia && b instanceof BigInteger bib) return bia.add(bib);
        a = DafnyForce(a);
        b = DafnyForce(b);
        if (a instanceof BigInteger bia2 && b instanceof BigInteger bib2) return bia2.add(bib2);
        if (a instanceof DafnyReal ra && b instanceof DafnyReal rb) return ra.add(rb);
        if (a instanceof DafnyChar ca && b instanceof DafnyChar cb) return ca.add(cb);
        if (a instanceof DafnyStr || b instanceof DafnyStr) return DafnyAsStr(a).concat(DafnyAsStr(b));
        if (a instanceof DafnySeq qa && b instanceof DafnySeq qb) return qa.concat(qb);
        if (a instanceof DafnySet sa && b instanceof DafnySet sb) return sa.union(sb);
        if (a instanceof DafnyMultiSet msa && b instanceof DafnyMultiSet msb) return msa.union(msb);
        if (a instanceof DafnyMap ma && b instanceof DafnyMap mb) return ma.union(mb);
        return DafnyInt(a).add(DafnyInt(b));
    }
    public static Object DafnySub(Object a, Object b) {
        if (a instanceof BigInteger bia && b instanceof BigInteger bib) return bia.subtract(bib);
        a = DafnyForce(a);
        b = DafnyForce(b);
        if (a instanceof BigInteger bia2 && b instanceof BigInteger bib2) return bia2.subtract(bib2);
        if (a instanceof DafnyReal ra && b instanceof DafnyReal rb) return ra.sub(rb);
        if (a instanceof DafnyChar ca && b instanceof DafnyChar cb) return ca.sub(cb);
        if (a instanceof DafnySet sa && b instanceof DafnySet sb) return sa.diff(sb);
        if (a instanceof DafnyMultiSet msa && b instanceof DafnyMultiSet msb) return msa.diff(msb);
        if (a instanceof DafnyMap ma && b instanceof DafnySet ks) return ma.diff(ks);
        return DafnyInt(a).subtract(DafnyInt(b));
    }
    public static Object DafnyMul(Object a, Object b) {
        if (a instanceof BigInteger bia && b instanceof BigInteger bib) return bia.multiply(bib);
        a = DafnyForce(a);
        b = DafnyForce(b);
        if (a instanceof BigInteger bia2 && b instanceof BigInteger bib2) return bia2.multiply(bib2);
        if (a instanceof DafnyReal ra && b instanceof DafnyReal rb) return ra.mul(rb);
        if (a instanceof DafnySet sa && b instanceof DafnySet sb) return sa.inter(sb);
        if (a instanceof DafnyMultiSet msa && b instanceof DafnyMultiSet msb) return msa.inter(msb);
        return DafnyInt(a).multiply(DafnyInt(b));
    }
    public static Object DafnyDiv(Object a, Object b) {
        a = DafnyForce(a);
        b = DafnyForce(b);
        if (a instanceof DafnyReal ra && b instanceof DafnyReal rb) return ra.div(rb);
        BigInteger ia = DafnyInt(a);
        BigInteger ib = DafnyInt(b);
        BigInteger r = ia.remainder(ib);
        if (r.signum() < 0) return ia.subtract(r.add(ib.abs())).divide(ib);
        return ia.divide(ib);
    }
    public static BigInteger DafnyMod(Object a, Object b) {
        BigInteger ia = DafnyInt(a);
        BigInteger ib = DafnyInt(b);
        BigInteger r = ia.remainder(ib);
        return r.signum() < 0 ? r.add(ib.abs()) : r;
    }
    public static BigInteger DafnyBvMask(BigInteger v, int w) {
        if (w <= 0) return BigInteger.ZERO;
        return v.and(BigInteger.ONE.shiftLeft(w).subtract(BigInteger.ONE));
    }
    public static BigInteger DafnyBvRotl(Object a, Object shift, int w) {
        if (w <= 0) return BigInteger.ZERO;
        BigInteger mask = BigInteger.ONE.shiftLeft(w).subtract(BigInteger.ONE);
        int k = DafnyInt(shift).remainder(BigInteger.valueOf(w)).intValueExact();
        BigInteger v = DafnyInt(a).and(mask);
        return v.shiftLeft(k).or(v.shiftRight(w - k)).and(mask);
    }
    public static BigInteger DafnyBvRotr(Object a, Object shift, int w) {
        if (w <= 0) return BigInteger.ZERO;
        BigInteger mask = BigInteger.ONE.shiftLeft(w).subtract(BigInteger.ONE);
        int k = DafnyInt(shift).remainder(BigInteger.valueOf(w)).intValueExact();
        BigInteger v = DafnyInt(a).and(mask);
        return v.shiftRight(k).or(v.shiftLeft(w - k)).and(mask);
    }
    public static BigInteger DafnyLen(Object v) {
        v = DafnyForce(v);
        if (v instanceof DafnyStr s) return BigInteger.valueOf(s.length());
        if (v instanceof DafnySeq q) return BigInteger.valueOf(q.count());
        if (v instanceof DafnySet st) return BigInteger.valueOf(st.count());
        if (v instanceof DafnyMultiSet ms) return ms.totalCount();
        if (v instanceof DafnyMap mp) return BigInteger.valueOf(mp.count());
        if (v instanceof DafnyArray a) return a.length(0);
        return BigInteger.ZERO;
    }
    public static Object DafnySeqAt(Object s, Object i) {
        s = DafnyForce(s);
        if (s instanceof DafnyMap m) return m.get(i);
        if (s instanceof DafnyMultiSet ms) return ms.countOf(i);
        int idx = DafnyInt(i).intValueExact();
        if (s instanceof DafnyStr st) return st.at(idx);
        if (s instanceof DafnySeq q) return q.at(idx);
        if (s instanceof DafnyArray a) return a.get(idx);
        throw new ClassCastException("Cannot index " + (s == null ? "null" : s.getClass().getSimpleName()));
    }
    public static Object DafnySeqSlice(Object s, Object loObj, Object hiObj, boolean isCharSeq) {
        s = DafnyForce(s);
        java.lang.Integer lo = loObj == null ? null : DafnyInt(loObj).intValueExact();
        java.lang.Integer hi = hiObj == null ? null : DafnyInt(hiObj).intValueExact();
        if (s instanceof DafnyStr st) return st.slice(lo, hi);
        if (s instanceof DafnyArray a) return a.slice(loObj, hiObj, isCharSeq);
        if (s instanceof DafnySeq q) {
            DafnySeq sl = q.slice(lo, hi);
            return isCharSeq ? DafnyStr.fromSeq(sl.elems) : sl;
        }
        throw new ClassCastException("Cannot slice");
    }
    public static Object DafnySeqUpdate(Object s, Object idx, Object val) {
        s = DafnyForce(s);
        if (s instanceof DafnyMap m) return m.update(idx, val);
        if (s instanceof DafnyMultiSet ms) return ms.update(idx, DafnyInt(val));
        int i = DafnyInt(idx).intValueExact();
        if (s instanceof DafnyStr st) return st.update(i, (DafnyChar) DafnyForce(val));
        if (s instanceof DafnySeq q) return q.update(i, val);
        throw new ClassCastException("Cannot update");
    }
    public static boolean DafnySeqPrefix(Object a, Object b, boolean strict) {
        a = DafnyForce(a);
        b = DafnyForce(b);
        if (a instanceof DafnyStr sa && b instanceof DafnyStr sb) return sa.prefix(sb, strict);
        if (a instanceof DafnyStr || b instanceof DafnyStr) return DafnyAsStr(a).prefix(DafnyAsStr(b), strict);
        if (a instanceof DafnySeq qa && b instanceof DafnySeq qb) return qa.prefix(qb, strict);
        return false;
    }
    public static boolean DafnyHas(Object coll, Object elem) {
        coll = DafnyForce(coll);
        if (coll instanceof DafnySet st) return st.contains(elem);
        if (coll instanceof DafnyMultiSet ms) return ms.countOf(elem).signum() > 0;
        if (coll instanceof DafnyMap mp) return mp.contains(elem);
        if (coll instanceof DafnyStr s) return s.contains((DafnyChar) DafnyForce(elem));
        if (coll instanceof DafnySeq q) return q.contains(elem);
        return false;
    }
    public static boolean DafnyDisjoint(Object a, Object b) {
        a = DafnyForce(a);
        b = DafnyForce(b);
        if (a instanceof DafnySet sa && b instanceof DafnySet sb) return sa.isDisjoint(sb);
        if (a instanceof DafnyMultiSet msa && b instanceof DafnyMultiSet msb) return msa.isDisjoint(msb);
        return true;
    }
    /** A failed `expect`. */
    public static final class DafnyHalt extends RuntimeException {
        public DafnyHalt(String message) { super(message); }
    }
    public static void DafnyRunMain(Runnable main) {
        try {
            main.run();
        } catch (DafnyHalt e) {
            System.out.println("[Program halted] " + e.getMessage());
            System.exit(1);
        }
    }
    public static Object DafnyMainArgs(String[] args) {
        Object[] all = new Object[args.length + 1];
        all[0] = DafnyStr.fromString("java");
        for (int i = 0; i < args.length; i++) all[i + 1] = DafnyStr.fromString(args[i]);
        return DafnySeq.fromItems(all);
    }
    public static boolean DafnyIsTypeObj(Object v, String tname, boolean nullable) {
        if (v == null) return nullable;
        v = DafnyForce(v);
        return v instanceof IDafnyTyped t && t._dafnyTypes().contains(tname);
    }
    public static Iterable<Object> DafnyIterColl(Object c) {
        c = DafnyForce(c);
        if (c instanceof DafnySet s) return DafnyHashOrder(s.elems, x -> x);
        if (c instanceof DafnySeq q) return q.elems;
        if (c instanceof DafnyStr st) {
            ArrayList<Object> list = new ArrayList<>(st.codes.length);
            for (int code : st.codes) list.add(new DafnyChar(code));
            return list;
        }
        if (c instanceof DafnyMap m) {
            ArrayList<Object> list = new ArrayList<>(m.entries.size());
            for (DafnyPair p : DafnyHashOrder(m.entries, e -> e.key)) list.add(p.key);
            return list;
        }
        if (c instanceof DafnyMultiSet ms) {
            ArrayList<Object> list = new ArrayList<>(ms.pairs.size());
            for (DafnyPair p : DafnyHashOrder(ms.pairs, e -> e.key)) if (((BigInteger) p.val).signum() > 0) list.add(p.key);
            return list;
        }
        return java.util.Collections.emptyList();
    }
    public static Iterable<BigInteger> DafnyIntUp(BigInteger lo) {
        return () -> new java.util.Iterator<BigInteger>() {
            BigInteger cur = lo;
            @Override public boolean hasNext() { return true; }
            @Override public BigInteger next() {
                BigInteger v = cur;
                cur = cur.add(BigInteger.ONE);
                return v;
            }
        };
    }
    public static Iterable<BigInteger> DafnyIntDown(BigInteger hi) {
        return () -> new java.util.Iterator<BigInteger>() {
            BigInteger cur = hi;
            @Override public boolean hasNext() { return true; }
            @Override public BigInteger next() {
                BigInteger v = cur;
                cur = cur.subtract(BigInteger.ONE);
                return v;
            }
        };
    }
    public static Iterable<BigInteger> DafnyIntAll() {
        return () -> new java.util.Iterator<BigInteger>() {
            BigInteger k = BigInteger.ZERO;
            boolean neg = false;
            @Override public boolean hasNext() { return true; }
            @Override public BigInteger next() {
                if (k.signum() == 0) { k = BigInteger.ONE; neg = false; return BigInteger.ZERO; }
                if (!neg) { neg = true; return k; }
                BigInteger v = k.negate();
                k = k.add(BigInteger.ONE);
                neg = false;
                return v;
            }
        };
    }
    public static Iterable<Object> DafnyCharIter(boolean unicode) {
        return () -> new java.util.Iterator<Object>() {
            int c = 0;
            final int max = unicode ? 0x110000 : 0x10000;
            @Override public boolean hasNext() { return c < max; }
            @Override public Object next() {
                int v = c++;
                if (unicode && c == 0xD800) c = 0xE000;
                return new DafnyChar(v);
            }
        };
    }
"#;
