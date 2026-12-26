use bayleaf_resolve::types::Ty;

use crate::common::GO_RESERVED;
use crate::dast::{CompiledProgram, escape_string_lit, sanitize_ident};

pub fn go_ident(raw: &str) -> String {
    let s = sanitize_ident(raw, GO_RESERVED);
    if matches!(
        s.as_str(),
        "fmt" | "big" | "os" | "strings" | "utf16" | "init" | "main"
    ) {
        format!("d_{s}")
    } else {
        s
    }
}

pub fn go_field_ident(raw: &str) -> String {
    format!("f_{}", go_ident(raw))
}

pub fn clean_go_int_lit(s: &str) -> String {
    if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        let clean = hex.replace('_', "");
        return format!("DafnyBigIntHex(\"{clean}\")");
    }
    let clean = s.replace('_', "");
    let stripped = clean.trim_start_matches('0');
    let digits = if stripped.is_empty() { "0" } else { stripped };
    digits.parse::<i64>().map_or_else(
        |_| format!("DafnyBigInt(\"{digits}\")"),
        |n| format!("big.NewInt({n})"),
    )
}

pub fn go_string_lit(s: &str, raw_units: Option<&[u16]>) -> String {
    raw_units.map_or_else(
        || format!("DafnyStrFromString(\"{}\")", escape_string_lit(s, false)),
        |units| {
            let units: Vec<String> = units.iter().map(u16::to_string).collect();
            format!("DafnyStrFromUnits([]rune{{{}}})", units.join(", "))
        },
    )
}

fn go_display_ty(cp: &CompiledProgram<'_>, ty: &Ty) -> String {
    match cp.unwrap_ty(ty) {
        Ty::Bool => "bool".to_owned(),
        Ty::Int | Ty::Nat | Ty::Ordinal => "dafny.Int".to_owned(),
        Ty::Real => "dafny.Real".to_owned(),
        Ty::Fp32 => "float32".to_owned(),
        Ty::Fp64 => "float64".to_owned(),
        Ty::Char => "dafny.Char".to_owned(),
        Ty::BitVec(w) => match w {
            0..=8 => "uint8".to_owned(),
            9..=16 => "uint16".to_owned(),
            17..=32 => "uint32".to_owned(),
            33..=64 => "uint64".to_owned(),
            _ => "dafny.Int".to_owned(),
        },
        Ty::Seq(_) => "dafny.Sequence".to_owned(),
        Ty::Set(_) | Ty::ISet(_) => "dafny.Set".to_owned(),
        Ty::MultiSet(_) => "dafny.MultiSet".to_owned(),
        Ty::Map(_, _) | Ty::IMap(_, _) => "dafny.Map".to_owned(),
        Ty::Class { name, .. }
        | Ty::Newtype { name, .. }
        | Ty::Datatype { name, .. }
        | Ty::Trait { name, .. } => format!("main.{name}"),
        Ty::Arrow { params, ret, .. } => go_arrow_display_name(cp, params, ret),
        _ => "any".to_owned(),
    }
}

pub fn go_arrow_display_name(cp: &CompiledProgram<'_>, params: &[Ty], ret: &Ty) -> String {
    let ps: Vec<String> = params.iter().map(|p| go_display_ty(cp, p)).collect();
    let rs = go_display_ty(cp, ret);
    format!("func({}) {rs}", ps.join(", "))
}

pub const GO_PRELUDE: &str = r#"
var _optimizeWrappers bool = true
var _unicodeChar bool = true

type IDafnyTyped interface {
	DafnyTypes() map[string]bool
}

type DafnyDt interface {
	IDafnyTyped
	DafnyDtName() string
	DafnyTag() string
	DafnyDisplay() string
	DafnyUnwrapped() bool
	DafnyIsCo() bool
	DafnyStrFields() map[string]bool
	DafnyFieldNames() []string
	DafnyFieldValues() []any
	DafnyUpdate(updates ...DafnyPair) DafnyDt
}

type DafnyPair struct {
	Key any
	Val any
}

func DafnyBigInt(s string) *big.Int {
	v, _ := new(big.Int).SetString(s, 10)
	return v
}

func DafnyBigIntHex(s string) *big.Int {
	v, _ := new(big.Int).SetString(s, 16)
	return v
}

func DafnyExit(code int) {
	os.Exit(code)
}

type DafnyObject struct {
	_id byte
}

func (*DafnyObject) String() string {
	return "object"
}

type DafnyChar struct {
	Code rune
}

func (c DafnyChar) Val() string {
	return string(c.Code)
}

func DafnyEscapeChar(c string) string {
	switch c {
	case "\x00":
		return "\\0"
	case "\t":
		return "\\t"
	case "\n":
		return "\\n"
	case "\r":
		return "\\r"
	case "\\":
		return "\\\\"
	case "\"":
		return "\\\""
	case "'":
		return "\\'"
	default:
		return c
	}
}

func (c DafnyChar) String() string {
	return "'" + DafnyEscapeChar(c.Val()) + "'"
}

type DafnyStr struct {
	Codes []rune
}

func DafnyStrFromString(s string) DafnyStr {
	if !_unicodeChar {
		units := utf16.Encode([]rune(s))
		arr := make([]rune, len(units))
		for i, u := range units {
			arr[i] = rune(u)
		}
		return DafnyStr{Codes: arr}
	}
	return DafnyStr{Codes: []rune(s)}
}

func DafnyStrFromUnits(units []rune) DafnyStr {
	cp := make([]rune, len(units))
	copy(cp, units)
	return DafnyStr{Codes: cp}
}

func DafnyStrFromSeq(elems []any) DafnyStr {
	arr := make([]rune, len(elems))
	for i, e := range elems {
		arr[i] = DafnyCharCode(e)
	}
	return DafnyStr{Codes: arr}
}

func (s DafnyStr) Length() int { return len(s.Codes) }
func (s DafnyStr) At(idx int) DafnyChar { return DafnyChar{Code: s.Codes[idx]} }
func (s DafnyStr) Slice(lo *int, hi *int) DafnyStr {
	start := 0
	if lo != nil && *lo > 0 {
		start = *lo
	}
	end := len(s.Codes)
	if hi != nil && *hi < end {
		end = *hi
	}
	if end < start {
		end = start
	}
	arr := make([]rune, end-start)
	copy(arr, s.Codes[start:end])
	return DafnyStr{Codes: arr}
}
func (s DafnyStr) Update(idx int, val DafnyChar) DafnyStr {
	arr := make([]rune, len(s.Codes))
	copy(arr, s.Codes)
	arr[idx] = val.Code
	return DafnyStr{Codes: arr}
}
func (s DafnyStr) Concat(other DafnyStr) DafnyStr {
	arr := make([]rune, len(s.Codes)+len(other.Codes))
	copy(arr, s.Codes)
	copy(arr[len(s.Codes):], other.Codes)
	return DafnyStr{Codes: arr}
}
func (s DafnyStr) Contains(c DafnyChar) bool {
	for _, code := range s.Codes {
		if code == c.Code {
			return true
		}
	}
	return false
}
func (s DafnyStr) Prefix(other DafnyStr, strict bool) bool {
	if strict {
		if len(s.Codes) >= len(other.Codes) {
			return false
		}
	} else {
		if len(s.Codes) > len(other.Codes) {
			return false
		}
	}
	for i := range s.Codes {
		if s.Codes[i] != other.Codes[i] {
			return false
		}
	}
	return true
}
func (s DafnyStr) RawString() string {
	var sb strings.Builder
	for _, c := range s.Codes {
		sb.WriteRune(c)
	}
	return sb.String()
}
func (s DafnyStr) SeqString() string {
	parts := make([]string, len(s.Codes))
	for i, c := range s.Codes {
		parts[i] = DafnyChar{Code: c}.String()
	}
	return "[" + strings.Join(parts, ", ") + "]"
}
func (s DafnyStr) EscapedString() string {
	var sb strings.Builder
	sb.WriteByte('"')
	for _, c := range s.Codes {
		sb.WriteString(DafnyEscapeChar(string(c)))
	}
	sb.WriteByte('"')
	return sb.String()
}

type DafnyReal struct {
	Num *big.Int
	Den *big.Int
}

func NewDafnyReal(num *big.Int, den *big.Int) DafnyReal {
	n := new(big.Int).Set(num)
	d := new(big.Int).Set(den)
	if d.Sign() < 0 {
		n.Neg(n)
		d.Neg(d)
	}
	if n.Sign() == 0 {
		return DafnyReal{Num: big.NewInt(0), Den: big.NewInt(1)}
	}
	g := new(big.Int).GCD(nil, nil, new(big.Int).Abs(n), d)
	if g.Cmp(big.NewInt(1)) > 0 {
		n.Quo(n, g)
		d.Quo(d, g)
	}
	return DafnyReal{Num: n, Den: d}
}

func DafnyRealFromStr(s string) DafnyReal {
	s = strings.ReplaceAll(s, "_", "")
	neg := strings.HasPrefix(s, "-")
	s = strings.TrimPrefix(s, "-")
	dot := strings.IndexByte(s, '.')
	ip := s
	fp := ""
	if dot >= 0 {
		ip = s[:dot]
		fp = strings.TrimRight(s[dot+1:], "0")
	}
	if ip == "" {
		ip = "0"
	}
	num, _ := new(big.Int).SetString(ip+fp, 10)
	if neg && num.Sign() != 0 {
		num.Neg(num)
	}
	den := new(big.Int).Exp(big.NewInt(10), big.NewInt(int64(len(fp))), nil)
	return NewDafnyReal(num, den)
}

func (r DafnyReal) Add(b DafnyReal) DafnyReal {
	n := new(big.Int).Add(new(big.Int).Mul(r.Num, b.Den), new(big.Int).Mul(b.Num, r.Den))
	d := new(big.Int).Mul(r.Den, b.Den)
	return NewDafnyReal(n, d)
}
func (r DafnyReal) Sub(b DafnyReal) DafnyReal {
	return r.Add(NewDafnyReal(new(big.Int).Neg(b.Num), b.Den))
}
func (r DafnyReal) Mul(b DafnyReal) DafnyReal {
	return NewDafnyReal(new(big.Int).Mul(r.Num, b.Num), new(big.Int).Mul(r.Den, b.Den))
}
func (r DafnyReal) Div(b DafnyReal) DafnyReal {
	return NewDafnyReal(new(big.Int).Mul(r.Num, b.Den), new(big.Int).Mul(r.Den, b.Num))
}
func (r DafnyReal) Neg() DafnyReal {
	return NewDafnyReal(new(big.Int).Neg(r.Num), r.Den)
}
func (r DafnyReal) Floor() *big.Int {
	q, rem := new(big.Int).QuoRem(r.Num, r.Den, new(big.Int))
	if r.Num.Sign() < 0 && rem.Sign() != 0 {
		q.Sub(q, big.NewInt(1))
	}
	return q
}
func (r DafnyReal) Cmp(b DafnyReal) int {
	return new(big.Int).Mul(r.Num, b.Den).Cmp(new(big.Int).Mul(b.Num, r.Den))
}
func (r DafnyReal) String() string {
	if r.Num.Sign() == 0 {
		return "0.0"
	}
	if r.Den.Cmp(big.NewInt(1)) == 0 {
		return r.Num.String() + ".0"
	}
	d := new(big.Int).Set(r.Den)
	two := big.NewInt(2)
	five := big.NewInt(5)
	p2, p5 := 0, 0
	for new(big.Int).Rem(d, two).Sign() == 0 {
		d.Quo(d, two)
		p2++
	}
	for new(big.Int).Rem(d, five).Sign() == 0 {
		d.Quo(d, five)
		p5++
	}
	if d.Cmp(big.NewInt(1)) != 0 {
		return "(" + r.Num.String() + ".0 / " + r.Den.String() + ".0)"
	}
	k := p2
	if p5 > k {
		k = p5
	}
	scaled := new(big.Int).Set(r.Num)
	if k > p2 {
		scaled.Mul(scaled, new(big.Int).Exp(two, big.NewInt(int64(k-p2)), nil))
	}
	if k > p5 {
		scaled.Mul(scaled, new(big.Int).Exp(five, big.NewInt(int64(k-p5)), nil))
	}
	neg := scaled.Sign() < 0
	if neg {
		scaled.Neg(scaled)
	}
	digits := scaled.String()
	if len(digits) < k+1 {
		digits = strings.Repeat("0", k+1-len(digits)) + digits
	}
	cut := len(digits) - k
	prefix := ""
	if neg {
		prefix = "-"
	}
	return prefix + digits[:cut] + "." + digits[cut:]
}

type DafnyLazy struct {
	fn   func() any
	memo any
	done bool
}

func NewDafnyLazy(fn func() any) *DafnyLazy {
	return &DafnyLazy{fn: fn}
}

func (l *DafnyLazy) Value() any {
	if !l.done {
		l.memo = l.fn()
		l.done = true
	}
	return l.memo
}

// DafnyIter runs the body of an iterator. The body waits after each yield for the next MoveNext.
type DafnyIter struct {
	body     func(func())
	started  bool
	done     bool
	failure  any
	resume   chan struct{}
	produced chan bool
}

func DafnyNewIter(body func(func())) *DafnyIter {
	return &DafnyIter{body: body, resume: make(chan struct{}), produced: make(chan bool)}
}

func (it *DafnyIter) run() {
	defer func() {
		it.failure = recover()
		it.produced <- false
	}()
	it.body(func() {
		it.produced <- true
		<-it.resume
	})
}

func (it *DafnyIter) MoveNext() bool {
	if it.done {
		return false
	}
	if it.started {
		it.resume <- struct{}{}
	} else {
		it.started = true
		go it.run()
	}
	if <-it.produced {
		return true
	}
	it.done = true
	if it.failure != nil {
		panic(it.failure)
	}
	return false
}

func DafnyForce(v any) any {
	for {
		if l, ok := v.(*DafnyLazy); ok {
			v = l.Value()
		} else {
			return v
		}
	}
}

type DafnyArray struct {
	Data []any
	Dims []int
}

func NewDafnyArrayEmpty(dims ...int) *DafnyArray {
	return &DafnyArray{Data: []any{}, Dims: dims}
}
func (a *DafnyArray) Length(dim int) *big.Int {
	if dim < len(a.Dims) {
		return big.NewInt(int64(a.Dims[dim]))
	}
	return big.NewInt(0)
}
func (a *DafnyArray) flatIndex(idxs ...any) int {
	pos := 0
	for d, idx := range idxs {
		pos = pos*a.Dims[d] + int(DafnyInt(idx).Int64())
	}
	return pos
}
func (a *DafnyArray) Get(idxs ...any) any { return a.Data[a.flatIndex(idxs...)] }
func (a *DafnyArray) Set(val any, idxs ...any) { a.Data[a.flatIndex(idxs...)] = val }
func (a *DafnyArray) Slice(loObj any, hiObj any, isCharSeq bool) any {
	lo := 0
	if loObj != nil {
		lo = int(DafnyInt(loObj).Int64())
		if lo < 0 {
			lo = 0
		}
		if lo > len(a.Data) {
			lo = len(a.Data)
		}
	}
	hi := len(a.Data)
	if hiObj != nil {
		hi = int(DafnyInt(hiObj).Int64())
		if hi < lo {
			hi = lo
		}
		if hi > len(a.Data) {
			hi = len(a.Data)
		}
	}
	if isCharSeq {
		arr := make([]rune, hi-lo)
		for i := lo; i < hi; i++ {
			arr[i-lo] = DafnyCharCode(a.Data[i])
		}
		return DafnyStrFromUnits(arr)
	}
	list := make([]any, hi-lo)
	copy(list, a.Data[lo:hi])
	return DafnySeq{Elems: list}
}

type DafnySeq struct {
	Elems []any
}

func DafnySeqFromItems(items ...any) DafnySeq {
	cp := make([]any, len(items))
	copy(cp, items)
	return DafnySeq{Elems: cp}
}
func (q DafnySeq) Count() int { return len(q.Elems) }
func (q DafnySeq) At(idx int) any { return q.Elems[idx] }
func (q DafnySeq) Slice(lo *int, hi *int) DafnySeq {
	start := 0
	if lo != nil && *lo > 0 {
		start = *lo
	}
	end := len(q.Elems)
	if hi != nil && *hi < end {
		end = *hi
	}
	if end < start {
		end = start
	}
	res := make([]any, end-start)
	copy(res, q.Elems[start:end])
	return DafnySeq{Elems: res}
}
func (q DafnySeq) Update(idx int, val any) DafnySeq {
	res := make([]any, len(q.Elems))
	copy(res, q.Elems)
	res[idx] = val
	return DafnySeq{Elems: res}
}
func (q DafnySeq) Concat(other DafnySeq) DafnySeq {
	res := make([]any, len(q.Elems)+len(other.Elems))
	copy(res, q.Elems)
	copy(res[len(q.Elems):], other.Elems)
	return DafnySeq{Elems: res}
}
func (q DafnySeq) Contains(x any) bool {
	for _, e := range q.Elems {
		if DafnyEq(e, x) {
			return true
		}
	}
	return false
}
func (q DafnySeq) Prefix(other DafnySeq, strict bool) bool {
	if strict {
		if len(q.Elems) >= len(other.Elems) {
			return false
		}
	} else {
		if len(q.Elems) > len(other.Elems) {
			return false
		}
	}
	for i := range q.Elems {
		if !DafnyEq(q.Elems[i], other.Elems[i]) {
			return false
		}
	}
	return true
}

type DafnySet struct {
	Elems []any
}

func dafnyKeyHash(v any) uint64 {
	v = DafnyForce(v)
	signedHash := func(n int64) uint64 {
		if n >= 0 {
			return uint64(n) * 0x9e3779b97f4a7c15
		}
		return (^uint64(0) ^ uint64(-n)) * 0x9e3779b97f4a7c15 ^ 0x517cc1b727220a95
	}
	switch x := v.(type) {
	case nil:
		return 0x9e3779b97f4a7c15
	case bool:
		if x {
			return 1
		}
		return 2
	case *big.Int:
		if x.IsInt64() {
			return signedHash(x.Int64())
		}
		if x.IsUint64() {
			return x.Uint64() * 0x9e3779b97f4a7c15
		}
		h := uint64(0xcbf29ce484222325)
		if x.Sign() < 0 {
			h = (h ^ 1) * 0x100000001b3
		}
		for _, w := range x.Bits() {
			h = (h ^ uint64(w)) * 0x100000001b3
		}
		return h
	case DafnyChar:
		return uint64(x.Code)*0x9e3779b97f4a7c15 ^ 0x517cc1b727220a95
	case string:
		h := uint64(0xcbf29ce484222325)
		for i := 0; i < len(x); i++ {
			h = (h ^ uint64(x[i])) * 0x100000001b3
		}
		return h
	case DafnyStr:
		h := uint64(0xcbf29ce484222325)
		for _, c := range x.Codes {
			ch := uint64(c)*0x9e3779b97f4a7c15 ^ 0x517cc1b727220a95
			h = (h ^ ch) * 0x100000001b3
		}
		return h
	case int:
		return signedHash(int64(x))
	case int8:
		return signedHash(int64(x))
	case int16:
		return signedHash(int64(x))
	case int32:
		return signedHash(int64(x))
	case int64:
		return signedHash(x)
	case uint:
		return uint64(x) * 0x9e3779b97f4a7c15
	case uint64:
		return x * 0x9e3779b97f4a7c15
	case uint32:
		return uint64(x) * 0x9e3779b97f4a7c15
	case uint16:
		return uint64(x) * 0x9e3779b97f4a7c15
	case uint8:
		return uint64(x) * 0x9e3779b97f4a7c15
	case DafnyTuple:
		h := uint64(0xcbf29ce484222325)
		for _, e := range x.Elems {
			h = (h ^ dafnyKeyHash(e)) * 0x100000001b3
		}
		return h
	case DafnySeq:
		h := uint64(0xcbf29ce484222325)
		for _, e := range x.Elems {
			h = (h ^ dafnyKeyHash(e)) * 0x100000001b3
		}
		return h
	case DafnyReal:
		h := uint64(0xcbf29ce484222325)
		h = (h ^ dafnyKeyHash(x.Num)) * 0x100000001b3
		h = (h ^ dafnyKeyHash(x.Den)) * 0x100000001b3
		return h
	case DafnySet:
		var h uint64
		for _, e := range x.Elems {
			h += dafnyKeyHash(e)
		}
		return h
	case DafnyMultiSet:
		var h uint64
		for _, p := range x.Pairs {
			h += dafnyKeyHash(p.Key) ^ dafnyKeyHash(p.Val)
		}
		return h
	case DafnyMap:
		var h uint64
		for _, p := range x.Entries {
			h += dafnyKeyHash(p.Key) ^ dafnyKeyHash(p.Val)
		}
		return h
	case DafnyDt:
		if x.DafnyIsCo() {
			return 0
		}
		vals := x.DafnyFieldValues()
		if x.DafnyUnwrapped() && len(vals) == 1 {
			return dafnyKeyHash(vals[0])
		}
		h := uint64(0xcbf29ce484222325)
		tag := x.DafnyTag()
		for i := 0; i < len(tag); i++ {
			h = (h ^ uint64(tag[i])) * 0x100000001b3
		}
		for _, e := range vals {
			h = (h ^ dafnyKeyHash(e)) * 0x100000001b3
		}
		return h
	default:
		return 0
	}
}

func NewDafnySet(items []any) DafnySet {
	s := DafnySet{Elems: make([]any, 0, len(items))}
	if len(items) < 16 {
		for _, item := range items {
			if !s.Contains(item) {
				s.Elems = append(s.Elems, item)
			}
		}
		return s
	}
	buckets := make(map[uint64][]int, len(items))
	for _, item := range items {
		h := dafnyKeyHash(item)
		dup := false
		for _, idx := range buckets[h] {
			if DafnyEq(s.Elems[idx], item) {
				dup = true
				break
			}
		}
		if !dup {
			buckets[h] = append(buckets[h], len(s.Elems))
			s.Elems = append(s.Elems, item)
		}
	}
	return s
}
func DafnySetFromItems(items ...any) DafnySet { return NewDafnySet(items) }
func (s DafnySet) Count() int { return len(s.Elems) }
func (s DafnySet) Contains(x any) bool {
	for _, e := range s.Elems {
		if DafnyEq(e, x) {
			return true
		}
	}
	return false
}
func (s DafnySet) Union(other DafnySet) DafnySet {
	res := make([]any, len(s.Elems), len(s.Elems)+len(other.Elems))
	copy(res, s.Elems)
	if len(s.Elems)+len(other.Elems) >= 16 {
		buckets := make(map[uint64][]int, len(res)+len(other.Elems))
		for i, e := range res {
			h := dafnyKeyHash(e)
			buckets[h] = append(buckets[h], i)
		}
		for _, e := range other.Elems {
			h := dafnyKeyHash(e)
			dup := false
			for _, idx := range buckets[h] {
				if DafnyEq(res[idx], e) {
					dup = true
					break
				}
			}
			if !dup {
				buckets[h] = append(buckets[h], len(res))
				res = append(res, e)
			}
		}
		return DafnySet{Elems: res}
	}
	for _, e := range other.Elems {
		if !s.Contains(e) {
			res = append(res, e)
		}
	}
	return DafnySet{Elems: res}
}
func (s DafnySet) Inter(other DafnySet) DafnySet {
	res := make([]any, 0)
	if len(s.Elems) >= 16 && len(other.Elems) >= 16 {
		buckets := make(map[uint64][]int, len(other.Elems))
		for i, e := range other.Elems {
			h := dafnyKeyHash(e)
			buckets[h] = append(buckets[h], i)
		}
		for _, e := range s.Elems {
			for _, idx := range buckets[dafnyKeyHash(e)] {
				if DafnyEq(other.Elems[idx], e) {
					res = append(res, e)
					break
				}
			}
		}
		return DafnySet{Elems: res}
	}
	for _, e := range s.Elems {
		if other.Contains(e) {
			res = append(res, e)
		}
	}
	return DafnySet{Elems: res}
}
func (s DafnySet) Diff(other DafnySet) DafnySet {
	res := make([]any, 0)
	if len(s.Elems) >= 16 && len(other.Elems) >= 16 {
		buckets := make(map[uint64][]int, len(other.Elems))
		for i, e := range other.Elems {
			h := dafnyKeyHash(e)
			buckets[h] = append(buckets[h], i)
		}
		for _, e := range s.Elems {
			found := false
			for _, idx := range buckets[dafnyKeyHash(e)] {
				if DafnyEq(other.Elems[idx], e) {
					found = true
					break
				}
			}
			if !found {
				res = append(res, e)
			}
		}
		return DafnySet{Elems: res}
	}
	for _, e := range s.Elems {
		if !other.Contains(e) {
			res = append(res, e)
		}
	}
	return DafnySet{Elems: res}
}
func (s DafnySet) IsSubset(other DafnySet, strict bool) bool {
	if strict {
		if len(s.Elems) >= len(other.Elems) {
			return false
		}
	} else {
		if len(s.Elems) > len(other.Elems) {
			return false
		}
	}
	for _, e := range s.Elems {
		if !other.Contains(e) {
			return false
		}
	}
	return true
}
func (s DafnySet) IsDisjoint(other DafnySet) bool {
	for _, e := range s.Elems {
		if other.Contains(e) {
			return false
		}
	}
	return true
}
func (s DafnySet) Subsets(strict bool) []any {
	n := len(s.Elems)
	total := 1 << n
	if strict && total > 0 {
		total--
	}
	out := make([]any, 0, total)
	for mask := 0; mask < total; mask++ {
		sub := make([]any, 0)
		for i := 0; i < n; i++ {
			if (mask & (1 << i)) != 0 {
				sub = append(sub, s.Elems[i])
			}
		}
		out = append(out, DafnySet{Elems: sub})
	}
	return out
}

type DafnyMultiSet struct {
	Pairs []DafnyPair
}

func NewDafnyMultiSet(pairs []DafnyPair) DafnyMultiSet {
	out := make([]DafnyPair, 0, len(pairs))
	if len(pairs) < 16 {
		for _, p := range pairs {
			c := p.Val.(*big.Int)
			if c.Sign() > 0 {
				out = dafnyAddCount(out, p.Key, c)
			}
		}
		return DafnyMultiSet{Pairs: out}
	}
	buckets := make(map[uint64][]int, len(pairs))
	for _, p := range pairs {
		c := p.Val.(*big.Int)
		if c.Sign() <= 0 {
			continue
		}
		h := dafnyKeyHash(p.Key)
		merged := false
		for _, idx := range buckets[h] {
			if DafnyEq(out[idx].Key, p.Key) {
				out[idx].Val = new(big.Int).Add(out[idx].Val.(*big.Int), c)
				merged = true
				break
			}
		}
		if !merged {
			buckets[h] = append(buckets[h], len(out))
			out = append(out, DafnyPair{Key: p.Key, Val: new(big.Int).Set(c)})
		}
	}
	return DafnyMultiSet{Pairs: out}
}

// Never mutates a stored *big.Int, so counts can be shared between multisets.
func dafnyAddCount(out []DafnyPair, k any, c *big.Int) []DafnyPair {
	for i := range out {
		if DafnyEq(out[i].Key, k) {
			out[i].Val = new(big.Int).Add(out[i].Val.(*big.Int), c)
			return out
		}
	}
	return append(out, DafnyPair{Key: k, Val: new(big.Int).Set(c)})
}
func DafnyMultiSetFromItems(items ...any) DafnyMultiSet { return DafnyMultiSetFromIter(items) }
func DafnyMultiSetFromIter(items []any) DafnyMultiSet {
	ps := make([]DafnyPair, len(items))
	one := big.NewInt(1)
	for i, x := range items {
		ps[i] = DafnyPair{Key: x, Val: one}
	}
	return NewDafnyMultiSet(ps)
}
func (m DafnyMultiSet) CountOf(k any) *big.Int {
	for _, p := range m.Pairs {
		if DafnyEq(p.Key, k) {
			return p.Val.(*big.Int)
		}
	}
	return big.NewInt(0)
}
func (m DafnyMultiSet) TotalCount() *big.Int {
	s := big.NewInt(0)
	for _, p := range m.Pairs {
		s.Add(s, p.Val.(*big.Int))
	}
	return s
}
func (m DafnyMultiSet) Update(k any, n *big.Int) DafnyMultiSet {
	ps := make([]DafnyPair, len(m.Pairs), len(m.Pairs)+1)
	copy(ps, m.Pairs)
	for i := range ps {
		// A key keeps its place when its count becomes zero.
		if DafnyEq(ps[i].Key, k) {
			ps[i] = DafnyPair{Key: k, Val: new(big.Int).Set(n)}
			return DafnyMultiSet{Pairs: ps}
		}
	}
	if n.Sign() > 0 {
		ps = append(ps, DafnyPair{Key: k, Val: new(big.Int).Set(n)})
	}
	return DafnyMultiSet{Pairs: ps}
}
func (m DafnyMultiSet) Union(other DafnyMultiSet) DafnyMultiSet {
	ps := make([]DafnyPair, 0, len(m.Pairs)+len(other.Pairs))
	for _, p := range m.Pairs {
		if p.Val.(*big.Int).Sign() > 0 {
			ps = append(ps, p)
		}
	}
	for _, p := range other.Pairs {
		if p.Val.(*big.Int).Sign() == 0 {
			continue
		}
		ps = dafnyAddCount(ps, p.Key, p.Val.(*big.Int))
	}
	return DafnyMultiSet{Pairs: ps}
}
func (m DafnyMultiSet) Diff(other DafnyMultiSet) DafnyMultiSet {
	ps := make([]DafnyPair, 0, len(m.Pairs))
	for _, p := range m.Pairs {
		c := new(big.Int).Sub(p.Val.(*big.Int), other.CountOf(p.Key))
		if c.Sign() > 0 {
			ps = append(ps, DafnyPair{Key: p.Key, Val: c})
		}
	}
	return DafnyMultiSet{Pairs: ps}
}
func (m DafnyMultiSet) Inter(other DafnyMultiSet) DafnyMultiSet {
	ps := make([]DafnyPair, 0, len(m.Pairs))
	for _, p := range m.Pairs {
		a := p.Val.(*big.Int)
		b := other.CountOf(p.Key)
		if b.Cmp(a) < 0 {
			a = b
		}
		if a.Sign() > 0 {
			ps = append(ps, DafnyPair{Key: p.Key, Val: a})
		}
	}
	return DafnyMultiSet{Pairs: ps}
}
func (m DafnyMultiSet) IsSubset(other DafnyMultiSet, strict bool) bool {
	for _, p := range m.Pairs {
		if p.Val.(*big.Int).Cmp(other.CountOf(p.Key)) > 0 {
			return false
		}
	}
	return !strict || m.TotalCount().Cmp(other.TotalCount()) < 0
}
func (m DafnyMultiSet) IsDisjoint(other DafnyMultiSet) bool {
	for _, p := range m.Pairs {
		if p.Val.(*big.Int).Sign() > 0 && other.CountOf(p.Key).Sign() > 0 {
			return false
		}
	}
	return true
}

type DafnyMap struct {
	Entries []DafnyPair
}

func NewDafnyMap(entries []DafnyPair) DafnyMap {
	out := make([]DafnyPair, 0, len(entries))
	if len(entries) < 16 {
		for _, p := range entries {
			out = dafnyPut(out, p)
		}
		return DafnyMap{Entries: out}
	}
	buckets := make(map[uint64][]int, len(entries))
	for _, p := range entries {
		h := dafnyKeyHash(p.Key)
		replaced := false
		for _, idx := range buckets[h] {
			if DafnyEq(out[idx].Key, p.Key) {
				out[idx].Val = p.Val
				replaced = true
				break
			}
		}
		if !replaced {
			buckets[h] = append(buckets[h], len(out))
			out = append(out, p)
		}
	}
	return DafnyMap{Entries: out}
}

// A later equal key replaces the value and keeps the earlier key.
func dafnyPut(out []DafnyPair, p DafnyPair) []DafnyPair {
	for i := range out {
		if DafnyEq(out[i].Key, p.Key) {
			out[i].Val = p.Val
			return out
		}
	}
	return append(out, p)
}
func DafnyMapFromPairs(pairs ...DafnyPair) DafnyMap { return NewDafnyMap(pairs) }
func (m DafnyMap) Count() int { return len(m.Entries) }
func (m DafnyMap) Contains(k any) bool {
	for _, p := range m.Entries {
		if DafnyEq(p.Key, k) {
			return true
		}
	}
	return false
}
func (m DafnyMap) Get(k any) any {
	for _, p := range m.Entries {
		if DafnyEq(p.Key, k) {
			return p.Val
		}
	}
	panic("key not found in map")
}
func (m DafnyMap) Update(k any, v any) DafnyMap {
	es := make([]DafnyPair, len(m.Entries), len(m.Entries)+1)
	copy(es, m.Entries)
	return DafnyMap{Entries: dafnyPut(es, DafnyPair{Key: k, Val: v})}
}
func (m DafnyMap) Union(other DafnyMap) DafnyMap {
	es := make([]DafnyPair, 0, len(m.Entries)+len(other.Entries))
	// The entries of the right side come first, as in Dafny.
	es = append(es, other.Entries...)
	for _, p := range m.Entries {
		if !other.Contains(p.Key) {
			es = append(es, p)
		}
	}
	return DafnyMap{Entries: es}
}
func (m DafnyMap) Diff(keys DafnySet) DafnyMap {
	es := make([]DafnyPair, 0)
	for _, p := range m.Entries {
		if !keys.Contains(p.Key) {
			es = append(es, p)
		}
	}
	return DafnyMap{Entries: es}
}
func (m DafnyMap) Keys() DafnySet {
	ks := make([]any, len(m.Entries))
	for i, p := range m.Entries {
		ks[i] = p.Key
	}
	return DafnySet{Elems: ks}
}
func (m DafnyMap) Values() DafnySet {
	vs := make([]any, len(m.Entries))
	for i, p := range m.Entries {
		vs[i] = p.Val
	}
	return NewDafnySet(vs)
}
func (m DafnyMap) Items() DafnySet {
	its := make([]any, len(m.Entries))
	for i, p := range m.Entries {
		its[i] = DafnyTuple{Elems: []any{p.Key, p.Val}}
	}
	return DafnySet{Elems: its}
}

type DafnyTuple struct {
	Elems []any
}

func DafnyNewTuple(elems ...any) DafnyTuple {
	cp := make([]any, len(elems))
	copy(cp, elems)
	return DafnyTuple{Elems: cp}
}

type DafnyFn struct {
	Call    func([]any) any
	Display string
}

func NewDafnyFn(call func([]any) any, display string) *DafnyFn {
	return &DafnyFn{Call: call, Display: display}
}
func (f *DafnyFn) Apply(args ...any) any {
	return f.Call(args)
}

func DafnyBool(v any) bool {
	return DafnyForce(v).(bool)
}
func DafnyInt(v any) *big.Int {
	v = DafnyForce(v)
	switch x := v.(type) {
	case *big.Int:
		return x
	case int:
		return big.NewInt(int64(x))
	case int64:
		return big.NewInt(x)
	case DafnyChar:
		return big.NewInt(int64(x.Code))
	default:
		panic(fmt.Sprintf("Expected *big.Int, got %T", v))
	}
}
func DafnyCharCode(v any) rune {
	v = DafnyForce(v)
	switch x := v.(type) {
	case DafnyChar:
		return x.Code
	case rune:
		return x
	default:
		return rune(DafnyInt(v).Int64())
	}
}
func DafnyAsReal(v any) DafnyReal {
	v = DafnyForce(v)
	if r, ok := v.(DafnyReal); ok {
		return r
	}
	return NewDafnyReal(DafnyInt(v), big.NewInt(1))
}
func DafnyAsStr(v any) DafnyStr {
	v = DafnyForce(v)
	switch x := v.(type) {
	case DafnyStr:
		return x
	case DafnySeq:
		return DafnyStrFromSeq(x.Elems)
	case string:
		return DafnyStrFromString(x)
	default:
		panic("Expected DafnyStr")
	}
}

func DafnyIsIntLike(v any) bool {
	switch v.(type) {
	case *big.Int, int, int64:
		return true
	default:
		return false
	}
}

func DafnyEq(a any, b any) bool {
	if bia, ok := a.(*big.Int); ok {
		if bib, ok2 := b.(*big.Int); ok2 {
			return bia.Cmp(bib) == 0
		}
	}
	if baa, ok := a.(bool); ok {
		if bbb, ok2 := b.(bool); ok2 {
			return baa == bbb
		}
	}
	a = DafnyForce(a)
	b = DafnyForce(b)
	if a == nil && b == nil {
		return true
	}
	if a == nil || b == nil {
		return false
	}
	if _, ok := a.(*DafnyArray); ok {
		return a == b
	}
	if _, ok := b.(*DafnyArray); ok {
		return false
	}
	if ba, ok := a.(bool); ok {
		bb, ok2 := b.(bool)
		return ok2 && ba == bb
	}
	if DafnyIsIntLike(a) && DafnyIsIntLike(b) {
		return DafnyInt(a).Cmp(DafnyInt(b)) == 0
	}
	if ra, ok := a.(DafnyReal); ok {
		rb, ok2 := b.(DafnyReal)
		return ok2 && ra.Cmp(rb) == 0
	}
	if ca, ok := a.(DafnyChar); ok {
		cb, ok2 := b.(DafnyChar)
		return ok2 && ca.Code == cb.Code
	}
	if sa, ok := a.(DafnyStr); ok {
		switch sb := b.(type) {
		case DafnyStr:
			if len(sa.Codes) != len(sb.Codes) {
				return false
			}
			for i := range sa.Codes {
				if sa.Codes[i] != sb.Codes[i] {
					return false
				}
			}
			return true
		case DafnySeq:
			if len(sa.Codes) != len(sb.Elems) {
				return false
			}
			for i := range sa.Codes {
				if sa.Codes[i] != DafnyCharCode(sb.Elems[i]) {
					return false
				}
			}
			return true
		}
		return false
	}
	if _, ok := b.(DafnyStr); ok {
		return DafnyEq(b, a)
	}
	if qa, ok := a.(DafnySeq); ok {
		qb, ok2 := b.(DafnySeq)
		if !ok2 || len(qa.Elems) != len(qb.Elems) {
			return false
		}
		for i := range qa.Elems {
			if !DafnyEq(qa.Elems[i], qb.Elems[i]) {
				return false
			}
		}
		return true
	}
	if ta, ok := a.(DafnyTuple); ok {
		tb, ok2 := b.(DafnyTuple)
		if !ok2 || len(ta.Elems) != len(tb.Elems) {
			return false
		}
		for i := range ta.Elems {
			if !DafnyEq(ta.Elems[i], tb.Elems[i]) {
				return false
			}
		}
		return true
	}
	if sta, ok := a.(DafnySet); ok {
		stb, ok2 := b.(DafnySet)
		return ok2 && sta.Count() == stb.Count() && sta.IsSubset(stb, false)
	}
	if msa, ok := a.(DafnyMultiSet); ok {
		msb, ok2 := b.(DafnyMultiSet)
		return ok2 && msa.IsSubset(msb, false) && msb.IsSubset(msa, false)
	}
	if ma, ok := a.(DafnyMap); ok {
		mb, ok2 := b.(DafnyMap)
		if !ok2 || ma.Count() != mb.Count() {
			return false
		}
		for _, p := range ma.Entries {
			if !mb.Contains(p.Key) || !DafnyEq(mb.Get(p.Key), p.Val) {
				return false
			}
		}
		return true
	}
	if da, ok := a.(DafnyDt); ok {
		db, ok2 := b.(DafnyDt)
		if !ok2 || da.DafnyDtName() != db.DafnyDtName() || da.DafnyTag() != db.DafnyTag() {
			return false
		}
		va := da.DafnyFieldValues()
		vb := db.DafnyFieldValues()
		if len(va) != len(vb) {
			return false
		}
		for i := range va {
			if !DafnyEq(va[i], vb[i]) {
				return false
			}
		}
		return true
	}
	return a == b
}

func DafnyCmp(a any, b any) (int, bool) {
	if bia, ok := a.(*big.Int); ok {
		if bib, ok2 := b.(*big.Int); ok2 {
			return bia.Cmp(bib), true
		}
	}
	if baa, ok := a.(bool); ok {
		if bbb, ok2 := b.(bool); ok2 {
			if baa == bbb {
				return 0, true
			}
			if baa {
				return 1, true
			}
			return -1, true
		}
	}
	a = DafnyForce(a)
	b = DafnyForce(b)
	if ba, ok := a.(bool); ok {
		if bb, ok2 := b.(bool); ok2 {
			if ba == bb {
				return 0, true
			}
			if ba {
				return 1, true
			}
			return -1, true
		}
	}
	if DafnyIsIntLike(a) && DafnyIsIntLike(b) {
		return DafnyInt(a).Cmp(DafnyInt(b)), true
	}
	if ra, ok := a.(DafnyReal); ok {
		if rb, ok2 := b.(DafnyReal); ok2 {
			return ra.Cmp(rb), true
		}
	}
	if ca, ok := a.(DafnyChar); ok {
		if cb, ok2 := b.(DafnyChar); ok2 {
			if ca.Code < cb.Code {
				return -1, true
			}
			if ca.Code > cb.Code {
				return 1, true
			}
			return 0, true
		}
	}
	if sa, ok := a.(DafnyStr); ok {
		if sb, ok2 := b.(DafnyStr); ok2 {
			n := len(sa.Codes)
			if len(sb.Codes) < n {
				n = len(sb.Codes)
			}
			for i := 0; i < n; i++ {
				if sa.Codes[i] < sb.Codes[i] {
					return -1, true
				}
				if sa.Codes[i] > sb.Codes[i] {
					return 1, true
				}
			}
			if len(sa.Codes) < len(sb.Codes) {
				return -1, true
			}
			if len(sa.Codes) > len(sb.Codes) {
				return 1, true
			}
			return 0, true
		}
	}
	if qa, ok := a.(DafnySeq); ok {
		if qb, ok2 := b.(DafnySeq); ok2 {
			n := len(qa.Elems)
			if len(qb.Elems) < n {
				n = len(qb.Elems)
			}
			for i := 0; i < n; i++ {
				d, ok3 := DafnyCmp(qa.Elems[i], qb.Elems[i])
				if !ok3 {
					return 0, false
				}
				if d != 0 {
					return d, true
				}
			}
			if len(qa.Elems) < len(qb.Elems) {
				return -1, true
			}
			if len(qa.Elems) > len(qb.Elems) {
				return 1, true
			}
			return 0, true
		}
	}
	if ta, ok := a.(DafnyTuple); ok {
		if tb, ok2 := b.(DafnyTuple); ok2 {
			n := len(ta.Elems)
			if len(tb.Elems) < n {
				n = len(tb.Elems)
			}
			for i := 0; i < n; i++ {
				d, ok3 := DafnyCmp(ta.Elems[i], tb.Elems[i])
				if !ok3 {
					return 0, false
				}
				if d != 0 {
					return d, true
				}
			}
			if len(ta.Elems) < len(tb.Elems) {
				return -1, true
			}
			if len(ta.Elems) > len(tb.Elems) {
				return 1, true
			}
			return 0, true
		}
	}
	return 0, false
}

func DafnyLess(a any, b any, orEq bool) bool {
	a = DafnyForce(a)
	b = DafnyForce(b)
	if sa, ok := a.(DafnySet); ok {
		if sb, ok2 := b.(DafnySet); ok2 {
			return sa.IsSubset(sb, !orEq)
		}
	}
	if msa, ok := a.(DafnyMultiSet); ok {
		if msb, ok2 := b.(DafnyMultiSet); ok2 {
			return msa.IsSubset(msb, !orEq)
		}
	}
	_, saOk := a.(DafnyStr)
	_, qaOk := a.(DafnySeq)
	_, sbOk := b.(DafnyStr)
	_, qbOk := b.(DafnySeq)
	if saOk || qaOk || sbOk || qbOk {
		return DafnySeqPrefix(a, b, !orEq)
	}
	d, ok := DafnyCmp(a, b)
	if !ok {
		return false
	}
	if orEq {
		return d <= 0
	}
	return d < 0
}

func DafnyToString(v any) string {
	v = DafnyForce(v)
	if v == nil {
		return "null"
	}
	switch x := v.(type) {
	case bool:
		if x {
			return "true"
		}
		return "false"
	case *big.Int:
		return x.String()
	case int:
		return fmt.Sprintf("%d", x)
	case int64:
		return fmt.Sprintf("%d", x)
	case DafnyReal:
		return x.String()
	case DafnyChar:
		if !_unicodeChar {
			return x.Val()
		}
		return x.String()
	case DafnyStr:
		if !_unicodeChar {
			return x.RawString()
		}
		return x.SeqString()
	case string:
		return DafnyStrFromString(x).SeqString()
	case DafnySet:
		parts := make([]string, len(x.Elems))
		for i, e := range x.Elems {
			parts[i] = DafnyToString(e)
		}
		return "{" + strings.Join(parts, ", ") + "}"
	case DafnyMultiSet:
		parts := make([]string, 0)
		one := big.NewInt(1)
		for _, p := range x.Pairs {
			ks := DafnyToString(p.Key)
			cnt := p.Val.(*big.Int)
			for j := big.NewInt(0); j.Cmp(cnt) < 0; j.Add(j, one) {
				parts = append(parts, ks)
			}
		}
		return "multiset{" + strings.Join(parts, ", ") + "}"
	case DafnyMap:
		parts := make([]string, len(x.Entries))
		for i, p := range x.Entries {
			parts[i] = DafnyToString(p.Key) + " := " + DafnyToString(p.Val)
		}
		return "map[" + strings.Join(parts, ", ") + "]"
	case DafnyDt:
		vals := x.DafnyFieldValues()
		if x.DafnyUnwrapped() && len(vals) == 1 {
			return DafnyToString(vals[0])
		}
		if x.DafnyIsCo() || len(vals) == 0 {
			return x.DafnyDisplay()
		}
		strFields := x.DafnyStrFields()
		fnames := x.DafnyFieldNames()
		parts := make([]string, len(vals))
		for i, val := range vals {
			if _unicodeChar && strFields[fnames[i]] {
				parts[i] = DafnyAsStr(val).EscapedString()
			} else {
				parts[i] = DafnyToString(val)
			}
		}
		return x.DafnyDisplay() + "(" + strings.Join(parts, ", ") + ")"
	case DafnyTuple:
		if len(x.Elems) == 1 {
			if _optimizeWrappers {
				return DafnyToString(x.Elems[0])
			}
			return "(" + DafnyToString(x.Elems[0]) + ")"
		}
		parts := make([]string, len(x.Elems))
		for i, e := range x.Elems {
			parts[i] = DafnyToString(e)
		}
		return "(" + strings.Join(parts, ", ") + ")"
	case DafnySeq:
		parts := make([]string, len(x.Elems))
		for i, e := range x.Elems {
			parts[i] = DafnyToString(e)
		}
		return "[" + strings.Join(parts, ", ") + "]"
	case *DafnyObject:
		return "object"
	case *DafnyFn:
		return x.Display
	default:
		return fmt.Sprintf("%v", v)
	}
}

// The value in each erased wrapper around `v`.
func dafnyUnwrap(v any) any {
	v = DafnyForce(v)
	for {
		dt, ok := v.(DafnyDt)
		if !ok || !dt.DafnyUnwrapped() {
			return v
		}
		vals := dt.DafnyFieldValues()
		if len(vals) != 1 {
			return v
		}
		v = DafnyForce(vals[0])
	}
}

func DafnyStrRaw(v any) string {
	v = dafnyUnwrap(v)
	if st, ok := v.(string); ok {
		return st
	}
	if !_unicodeChar {
		if c, ok := v.(DafnyChar); ok {
			return c.Val()
		}
	}
	return DafnyToString(v)
}

// The text of a string, as a Go string.
func DafnyPrintStr(v any) any {
	v = dafnyUnwrap(v)
	if q, ok := v.(DafnySeq); ok {
		v = DafnyStrFromSeq(q.Elems)
	}
	if s, ok := v.(DafnyStr); ok {
		return s.RawString()
	}
	return v
}

func DafnyPrint(args ...any) {
	for _, a := range args {
		fmt.Print(DafnyStrRaw(a))
	}
}

func DafnyAdd(a any, b any) any {
	if bia, ok := a.(*big.Int); ok {
		if bib, ok2 := b.(*big.Int); ok2 {
			return new(big.Int).Add(bia, bib)
		}
	}
	a = DafnyForce(a)
	b = DafnyForce(b)
	if bia, ok := a.(*big.Int); ok {
		if bib, ok2 := b.(*big.Int); ok2 {
			return new(big.Int).Add(bia, bib)
		}
	}
	if ra, ok := a.(DafnyReal); ok {
		if rb, ok2 := b.(DafnyReal); ok2 {
			return ra.Add(rb)
		}
	}
	if ca, ok := a.(DafnyChar); ok {
		if cb, ok2 := b.(DafnyChar); ok2 {
			return DafnyChar{Code: ca.Code + cb.Code}
		}
	}
	_, saOk := a.(DafnyStr)
	_, sbOk := b.(DafnyStr)
	if saOk || sbOk {
		return DafnyAsStr(a).Concat(DafnyAsStr(b))
	}
	if qa, ok := a.(DafnySeq); ok {
		if qb, ok2 := b.(DafnySeq); ok2 {
			return qa.Concat(qb)
		}
	}
	if sa, ok := a.(DafnySet); ok {
		if sb, ok2 := b.(DafnySet); ok2 {
			return sa.Union(sb)
		}
	}
	if msa, ok := a.(DafnyMultiSet); ok {
		if msb, ok2 := b.(DafnyMultiSet); ok2 {
			return msa.Union(msb)
		}
	}
	if ma, ok := a.(DafnyMap); ok {
		if mb, ok2 := b.(DafnyMap); ok2 {
			return ma.Union(mb)
		}
	}
	return new(big.Int).Add(DafnyInt(a), DafnyInt(b))
}

func DafnySub(a any, b any) any {
	if bia, ok := a.(*big.Int); ok {
		if bib, ok2 := b.(*big.Int); ok2 {
			return new(big.Int).Sub(bia, bib)
		}
	}
	a = DafnyForce(a)
	b = DafnyForce(b)
	if bia, ok := a.(*big.Int); ok {
		if bib, ok2 := b.(*big.Int); ok2 {
			return new(big.Int).Sub(bia, bib)
		}
	}
	if ra, ok := a.(DafnyReal); ok {
		if rb, ok2 := b.(DafnyReal); ok2 {
			return ra.Sub(rb)
		}
	}
	if ca, ok := a.(DafnyChar); ok {
		if cb, ok2 := b.(DafnyChar); ok2 {
			return DafnyChar{Code: ca.Code - cb.Code}
		}
	}
	if sa, ok := a.(DafnySet); ok {
		if sb, ok2 := b.(DafnySet); ok2 {
			return sa.Diff(sb)
		}
	}
	if msa, ok := a.(DafnyMultiSet); ok {
		if msb, ok2 := b.(DafnyMultiSet); ok2 {
			return msa.Diff(msb)
		}
	}
	if ma, ok := a.(DafnyMap); ok {
		if ks, ok2 := b.(DafnySet); ok2 {
			return ma.Diff(ks)
		}
	}
	return new(big.Int).Sub(DafnyInt(a), DafnyInt(b))
}

func DafnyMul(a any, b any) any {
	if bia, ok := a.(*big.Int); ok {
		if bib, ok2 := b.(*big.Int); ok2 {
			return new(big.Int).Mul(bia, bib)
		}
	}
	a = DafnyForce(a)
	b = DafnyForce(b)
	if bia, ok := a.(*big.Int); ok {
		if bib, ok2 := b.(*big.Int); ok2 {
			return new(big.Int).Mul(bia, bib)
		}
	}
	if ra, ok := a.(DafnyReal); ok {
		if rb, ok2 := b.(DafnyReal); ok2 {
			return ra.Mul(rb)
		}
	}
	if sa, ok := a.(DafnySet); ok {
		if sb, ok2 := b.(DafnySet); ok2 {
			return sa.Inter(sb)
		}
	}
	if msa, ok := a.(DafnyMultiSet); ok {
		if msb, ok2 := b.(DafnyMultiSet); ok2 {
			return msa.Inter(msb)
		}
	}
	return new(big.Int).Mul(DafnyInt(a), DafnyInt(b))
}

func DafnyDiv(a any, b any) any {
	a = DafnyForce(a)
	b = DafnyForce(b)
	if ra, ok := a.(DafnyReal); ok {
		if rb, ok2 := b.(DafnyReal); ok2 {
			return ra.Div(rb)
		}
	}
	ia := DafnyInt(a)
	ib := DafnyInt(b)
	q, r := new(big.Int).QuoRem(ia, ib, new(big.Int))
	if r.Sign() < 0 {
		if ib.Sign() < 0 {
			return q.Add(q, big.NewInt(1))
		}
		return q.Sub(q, big.NewInt(1))
	}
	return q
}

func DafnyMod(a any, b any) *big.Int {
	ia := DafnyInt(a)
	ib := DafnyInt(b)
	r := new(big.Int).Rem(ia, ib)
	if r.Sign() < 0 {
		if ib.Sign() < 0 {
			return r.Sub(r, ib)
		}
		return r.Add(r, ib)
	}
	return r
}

// Dafny's own Go code negates the minimum of a native type, which has no effect, and so its result
// for this value is not correct. This function gives the same result.
func DafnyModNative(a any, b any, w int) *big.Int {
	ia := DafnyInt(a)
	limit := new(big.Int).Lsh(big.NewInt(1), uint(w-1))
	if ia.Sign() >= 0 || ia.CmpAbs(limit) != 0 {
		return DafnyMod(a, b)
	}
	ib := new(big.Int).Abs(DafnyInt(b))
	r := new(big.Int).Rem(limit, ib)
	if r.Sign() == 0 {
		return r
	}
	r.Add(r, ib)
	if r.Cmp(limit) >= 0 {
		r.Sub(r, new(big.Int).Lsh(limit, 1))
	}
	return r
}

func DafnyBvMask(v *big.Int, w int) *big.Int {
	if w <= 0 {
		return big.NewInt(0)
	}
	mask := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), uint(w)), big.NewInt(1))
	return new(big.Int).And(v, mask)
}

func DafnyBvRotl(a any, shift any, w int) *big.Int {
	if w <= 0 {
		return big.NewInt(0)
	}
	mask := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), uint(w)), big.NewInt(1))
	k := uint(new(big.Int).Rem(DafnyInt(shift), big.NewInt(int64(w))).Int64())
	v := new(big.Int).And(DafnyInt(a), mask)
	left := new(big.Int).Lsh(v, k)
	right := new(big.Int).Rsh(v, uint(w)-k)
	return new(big.Int).And(new(big.Int).Or(left, right), mask)
}

func DafnyBvRotr(a any, shift any, w int) *big.Int {
	if w <= 0 {
		return big.NewInt(0)
	}
	mask := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), uint(w)), big.NewInt(1))
	k := uint(new(big.Int).Rem(DafnyInt(shift), big.NewInt(int64(w))).Int64())
	v := new(big.Int).And(DafnyInt(a), mask)
	right := new(big.Int).Rsh(v, k)
	left := new(big.Int).Lsh(v, uint(w)-k)
	return new(big.Int).And(new(big.Int).Or(right, left), mask)
}

func DafnyLen(v any) *big.Int {
	v = DafnyForce(v)
	switch x := v.(type) {
	case DafnyStr:
		return big.NewInt(int64(x.Length()))
	case DafnySeq:
		return big.NewInt(int64(x.Count()))
	case DafnySet:
		return big.NewInt(int64(x.Count()))
	case DafnyMultiSet:
		return x.TotalCount()
	case DafnyMap:
		return big.NewInt(int64(x.Count()))
	case *DafnyArray:
		return x.Length(0)
	default:
		return big.NewInt(0)
	}
}

func DafnySeqAt(s any, i any) any {
	s = DafnyForce(s)
	if m, ok := s.(DafnyMap); ok {
		return m.Get(i)
	}
	if ms, ok := s.(DafnyMultiSet); ok {
		return ms.CountOf(i)
	}
	idx := int(DafnyInt(i).Int64())
	switch x := s.(type) {
	case DafnyStr:
		return x.At(idx)
	case DafnySeq:
		return x.At(idx)
	case *DafnyArray:
		return x.Get(idx)
	default:
		panic(fmt.Sprintf("Cannot index %T", s))
	}
}

func DafnySeqSlice(s any, loObj any, hiObj any, isCharSeq bool) any {
	s = DafnyForce(s)
	var lo *int
	if loObj != nil {
		v := int(DafnyInt(loObj).Int64())
		lo = &v
	}
	var hi *int
	if hiObj != nil {
		v := int(DafnyInt(hiObj).Int64())
		hi = &v
	}
	switch x := s.(type) {
	case DafnyStr:
		return x.Slice(lo, hi)
	case *DafnyArray:
		return x.Slice(loObj, hiObj, isCharSeq)
	case DafnySeq:
		sl := x.Slice(lo, hi)
		if isCharSeq {
			return DafnyStrFromSeq(sl.Elems)
		}
		return sl
	default:
		panic("Cannot slice")
	}
}

func DafnySeqUpdate(s any, idx any, val any) any {
	s = DafnyForce(s)
	if m, ok := s.(DafnyMap); ok {
		return m.Update(idx, val)
	}
	if ms, ok := s.(DafnyMultiSet); ok {
		return ms.Update(idx, DafnyInt(val))
	}
	i := int(DafnyInt(idx).Int64())
	switch x := s.(type) {
	case DafnyStr:
		return x.Update(i, DafnyForce(val).(DafnyChar))
	case DafnySeq:
		return x.Update(i, val)
	default:
		panic("Cannot update")
	}
}

func DafnySeqPrefix(a any, b any, strict bool) bool {
	a = DafnyForce(a)
	b = DafnyForce(b)
	if sa, ok := a.(DafnyStr); ok {
		if sb, ok2 := b.(DafnyStr); ok2 {
			return sa.Prefix(sb, strict)
		}
		return sa.Prefix(DafnyAsStr(b), strict)
	}
	if sb, ok := b.(DafnyStr); ok {
		return DafnyAsStr(a).Prefix(sb, strict)
	}
	if qa, ok := a.(DafnySeq); ok {
		if qb, ok2 := b.(DafnySeq); ok2 {
			return qa.Prefix(qb, strict)
		}
	}
	return false
}

func DafnyHas(coll any, elem any) bool {
	coll = DafnyForce(coll)
	switch x := coll.(type) {
	case DafnySet:
		return x.Contains(elem)
	case DafnyMultiSet:
		return x.CountOf(elem).Sign() > 0
	case DafnyMap:
		return x.Contains(elem)
	case DafnyStr:
		return x.Contains(DafnyForce(elem).(DafnyChar))
	case DafnySeq:
		return x.Contains(elem)
	default:
		return false
	}
}

func DafnyDisjoint(a any, b any) bool {
	a = DafnyForce(a)
	b = DafnyForce(b)
	if sa, ok := a.(DafnySet); ok {
		if sb, ok2 := b.(DafnySet); ok2 {
			return sa.IsDisjoint(sb)
		}
	}
	if msa, ok := a.(DafnyMultiSet); ok {
		if msb, ok2 := b.(DafnyMultiSet); ok2 {
			return msa.IsDisjoint(msb)
		}
	}
	return true
}

// DafnyHalt is the panic value of a failed `expect`.
type DafnyHalt string

func DafnyCatchHalt() {
	if r := recover(); r != nil {
		if msg, ok := r.(DafnyHalt); ok {
			fmt.Println("[Program halted] " + string(msg))
			os.Exit(1)
		}
		panic(r)
	}
}

// DafnyTry calls recover with the message if body halts.
func DafnyTry(body func(), onHalt func(string)) {
	defer func() {
		if r := recover(); r != nil {
			msg, ok := r.(DafnyHalt)
			if !ok {
				panic(r)
			}
			onHalt(string(msg))
		}
	}()
	body()
}

func DafnyMainArgs() any {
	args := make([]any, len(os.Args))
	for i, a := range os.Args {
		args[i] = DafnyStrFromString(a)
	}
	return DafnySeqFromItems(args...)
}

func DafnyIsTypeObj(v any, tname string, nullable bool) bool {
	if v == nil {
		return nullable
	}
	v = DafnyForce(v)
	if t, ok := v.(IDafnyTyped); ok {
		return t.DafnyTypes()[tname]
	}
	return false
}

func DafnyIterColl(c any) []any {
	c = DafnyForce(c)
	switch x := c.(type) {
	case DafnySet:
		return x.Elems
	case DafnySeq:
		return x.Elems
	case DafnyStr:
		list := make([]any, len(x.Codes))
		for i, code := range x.Codes {
			list[i] = DafnyChar{Code: code}
		}
		return list
	case DafnyMap:
		list := make([]any, len(x.Entries))
		for i, p := range x.Entries {
			list[i] = p.Key
		}
		return list
	case DafnyMultiSet:
		list := make([]any, 0, len(x.Pairs))
		for _, p := range x.Pairs {
			if p.Val.(*big.Int).Sign() > 0 {
				list = append(list, p.Key)
			}
		}
		return list
	default:
		return []any{}
	}
}
"#;

pub const GO_FP_PRELUDE: &str = r#"
func DafnyRealFromF64(v float64) DafnyReal {
	bits := math.Float64bits(v)
	neg := (bits >> 63) != 0
	expBits := int((bits >> 52) & 0x7ff)
	frac := bits & ((1 << 52) - 1)
	mant := frac
	exp := -1074
	if expBits != 0 {
		mant = (1 << 52) | frac
		exp = expBits - 1023 - 52
	}
	if mant == 0 {
		return DafnyReal{Num: big.NewInt(0), Den: big.NewInt(1)}
	}
	for (mant&1) == 0 && exp < 0 {
		mant >>= 1
		exp++
	}
	m := new(big.Int).SetUint64(mant)
	if neg {
		m.Neg(m)
	}
	if exp >= 0 {
		return DafnyReal{Num: new(big.Int).Lsh(m, uint(exp)), Den: big.NewInt(1)}
	}
	return DafnyReal{Num: m, Den: new(big.Int).Lsh(big.NewInt(1), uint(-exp))}
}

func dafnyRatToFp(num *big.Int, den *big.Int, prec int, emax int, minSub int) float64 {
	if num.Sign() == 0 {
		return 0
	}
	neg := num.Sign() < 0
	a := new(big.Int).Abs(num)
	b := new(big.Int).Abs(den)
	e := a.BitLen() - b.BitLen()
	ok := false
	if e >= 0 {
		ok = a.Cmp(new(big.Int).Lsh(b, uint(e))) >= 0
	} else {
		ok = new(big.Int).Lsh(a, uint(-e)).Cmp(b) >= 0
	}
	if !ok {
		e--
	}
	if e > emax {
		if neg {
			return math.Inf(-1)
		}
		return math.Inf(1)
	}
	if e < minSub-1 {
		if neg {
			return math.Copysign(0, -1)
		}
		return 0
	}
	shift := e - (prec - 1)
	if shift < minSub {
		shift = minSub
	}
	var numS, denS *big.Int
	if shift >= 0 {
		numS = a
		denS = new(big.Int).Lsh(b, uint(shift))
	} else {
		numS = new(big.Int).Lsh(a, uint(-shift))
		denS = b
	}
	q, rem := new(big.Int).QuoRem(numS, denS, new(big.Int))
	twice := new(big.Int).Lsh(rem, 1)
	cmp := twice.Cmp(denS)
	if cmp > 0 || (cmp == 0 && q.Bit(0) == 1) {
		q.Add(q, big.NewInt(1))
	}
	mag := math.Ldexp(float64(q.Uint64()), shift)
	if neg {
		return -mag
	}
	return mag
}

func DafnyIntToF64(v *big.Int) float64 { return dafnyRatToFp(v, big.NewInt(1), 53, 1023, -1074) }
func DafnyIntToF32(v *big.Int) float32 { return float32(dafnyRatToFp(v, big.NewInt(1), 24, 127, -149)) }
func DafnyRealToF64(r DafnyReal) float64 { return dafnyRatToFp(r.Num, r.Den, 53, 1023, -1074) }
func DafnyRealToF32(r DafnyReal) float32 { return float32(dafnyRatToFp(r.Num, r.Den, 24, 127, -149)) }
func DafnyFpToInt(v float64) *big.Int {
	i, _ := new(big.Float).SetPrec(64).SetFloat64(v).Int(nil)
	if i == nil {
		return big.NewInt(0)
	}
	return i
}
func DafnyF64(v any) float64 {
	v = DafnyForce(v)
	switch x := v.(type) {
	case float64:
		return x
	case float32:
		return float64(x)
	default:
		panic(fmt.Sprintf("Expected float, got %T", v))
	}
}
func DafnyF32(v any) float32 {
	v = DafnyForce(v)
	switch x := v.(type) {
	case float32:
		return x
	case float64:
		return float32(x)
	default:
		panic(fmt.Sprintf("Expected float32, got %T", v))
	}
}
"#;
