
// === bayleaf lowered declarations ===

function $Alloc#SetRef(h: Heap, s: [Box]bool): bool;
axiom (forall h: Heap, s: [Box]bool, $bx: Box :: { $Alloc#SetRef(h, s), s[$bx] } (($Alloc#SetRef(h, s) && s[$bx]) ==> ((Unbox_Ref($bx) == null) || Unbox_Bool(read(h, Unbox_Ref($bx), alloc)))));
axiom (forall h: Heap, k: Heap, s: [Box]bool :: { $HeapSucc(h, k), $Alloc#SetRef(h, s) } (($HeapSucc(h, k) && $Alloc#SetRef(h, s)) ==> $Alloc#SetRef(k, s)));
function $Alloc#SeqRef(h: Heap, q: Seq): bool;
axiom (forall h: Heap, q: Seq, $i: int :: { $Alloc#SeqRef(h, q), Seq#Index(q, $i) } (($Alloc#SeqRef(h, q) && ((0 <= $i) && ($i < Seq#Length(q)))) ==> ((Unbox_Ref(Seq#Index(q, $i)) == null) || Unbox_Bool(read(h, Unbox_Ref(Seq#Index(q, $i)), alloc)))));
axiom (forall h: Heap, k: Heap, q: Seq :: { $HeapSucc(h, k), $Alloc#SeqRef(h, q) } (($HeapSucc(h, k) && $Alloc#SeqRef(h, q)) ==> $Alloc#SeqRef(k, q)));
function $Is__module.Color(d: DatatypeType): bool;
const _module.Color.Red: DatatypeType;
function is#_module.Color.Red(d: DatatypeType): bool;
const _module.Color.Green: DatatypeType;
function is#_module.Color.Green(d: DatatypeType): bool;
function _module.Color.Blue(a0: int): DatatypeType;
function is#_module.Color.Blue(d: DatatypeType): bool;
function _module.Color.v(d: DatatypeType): int;
axiom ((is#_module.Color.Red(_module.Color.Red) && !(is#_module.Color.Green(_module.Color.Red))) && !(is#_module.Color.Blue(_module.Color.Red)));
axiom $Is__module.Color(_module.Color.Red);
axiom ((is#_module.Color.Green(_module.Color.Green) && !(is#_module.Color.Red(_module.Color.Green))) && !(is#_module.Color.Blue(_module.Color.Green)));
axiom $Is__module.Color(_module.Color.Green);
axiom (forall $a0: int :: { _module.Color.Blue($a0) } (((is#_module.Color.Blue(_module.Color.Blue($a0)) && !(is#_module.Color.Red(_module.Color.Blue($a0)))) && !(is#_module.Color.Green(_module.Color.Blue($a0)))) && (_module.Color.v(_module.Color.Blue($a0)) == $a0)));
axiom (forall $a0: int :: { _module.Color.Blue($a0) } $Is__module.Color(_module.Color.Blue($a0)));
axiom (forall $a0: int :: { LitDt(_module.Color.Blue($a0)) } (LitDt(_module.Color.Blue($a0)) == _module.Color.Blue(LitInt($a0))));
axiom (forall d: DatatypeType :: { is#_module.Color.Red(d), $Is__module.Color(d) } { is#_module.Color.Green(d), $Is__module.Color(d) } { is#_module.Color.Blue(d), $Is__module.Color(d) } ($Is__module.Color(d) ==> ((is#_module.Color.Red(d) || is#_module.Color.Green(d)) || is#_module.Color.Blue(d))));
axiom (forall d: DatatypeType :: { is#_module.Color.Red(d) } (is#_module.Color.Red(d) ==> ((!(is#_module.Color.Green(d)) && !(is#_module.Color.Blue(d))) && (d == _module.Color.Red))));
axiom (forall d: DatatypeType :: { is#_module.Color.Green(d) } (is#_module.Color.Green(d) ==> ((!(is#_module.Color.Red(d)) && !(is#_module.Color.Blue(d))) && (d == _module.Color.Green))));
axiom (forall d: DatatypeType :: { is#_module.Color.Blue(d) } (is#_module.Color.Blue(d) ==> ((!(is#_module.Color.Red(d)) && !(is#_module.Color.Green(d))) && (d == _module.Color.Blue(_module.Color.v(d))))));
const unique _module.Cell.data: Field;
axiom (FDim(_module.Cell.data) == 0);
function _module.__default.P(v_2: int): bool;
function _module.__default.P#canCall(v_2: int): bool;
function _module.__default.P#requires(v_2: int): bool;
function _module.__default.P#pre(v_2: int): bool { (LitInt(0) < v_2) }
axiom (forall v_2: int :: { _module.__default.P#requires(v_2) } (_module.__default.P#requires(v_2) == (LitInt(0) < v_2)));
axiom (forall v_2: int :: { _module.__default.P#requires(v_2) } (_module.__default.P#requires(v_2) ==> _module.__default.P#canCall(v_2)));
axiom (forall v_2: int :: { _module.__default.P(v_2) } (_module.__default.P#canCall(v_2) ==> (_module.__default.P(v_2) == (LitInt(3) < v_2))));
function _module.__default.Even(v_3: int): bool;
function _module.__default.Even#canCall(v_3: int): bool;
function _module.__default.Even#requires(v_3: int): bool;
axiom (forall v_3: int :: { _module.__default.Even#requires(v_3) } (_module.__default.Even#requires(v_3) == true));
axiom (forall v_3: int :: { _module.__default.Even#requires(v_3) } (_module.__default.Even#requires(v_3) ==> _module.__default.Even#canCall(v_3)));
axiom (forall v_3: int :: { _module.__default.Even(v_3) } (_module.__default.Even#canCall(v_3) ==> (_module.__default.Even(v_3) == ((v_3 mod 2) == LitInt(0)))));
function _module.__default.PlainAnd(v_4: Seq, v_5: int, v_6: int): bool;
function _module.__default.PlainAnd#canCall(v_4: Seq, v_5: int, v_6: int): bool;
function _module.__default.PlainAnd#requires(v_4: Seq, v_5: int, v_6: int): bool;
axiom (forall v_4: Seq, v_5: int, v_6: int :: { _module.__default.PlainAnd#requires(v_4, v_5, v_6) } (_module.__default.PlainAnd#requires(v_4, v_5, v_6) == true));
axiom (forall v_4: Seq, v_5: int, v_6: int :: { _module.__default.PlainAnd#requires(v_4, v_5, v_6) } (_module.__default.PlainAnd#requires(v_4, v_5, v_6) ==> _module.__default.PlainAnd#canCall(v_4, v_5, v_6)));
axiom (forall v_4: Seq, v_5: int, v_6: int :: { _module.__default.PlainAnd(v_4, v_5, v_6) } (_module.__default.PlainAnd#canCall(v_4, v_5, v_6) ==> (((LitInt(3) < Seq#Length(v_4)) ==> ((v_5 < Unbox_Int(Seq#Index(v_4, LitInt(0)))) ==> ((v_6 < Div(Unbox_Int(Seq#Index(v_4, LitInt(1))), v_5)) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_4, LitInt(2))))))) && (_module.__default.PlainAnd(v_4, v_5, v_6) == (((((LitInt(3) < Seq#Length(v_4)) && (v_5 < Unbox_Int(Seq#Index(v_4, LitInt(0))))) && (v_6 < Div(Unbox_Int(Seq#Index(v_4, LitInt(1))), v_5))) && _module.__default.P(Unbox_Int(Seq#Index(v_4, LitInt(2))))) && (Mod(Unbox_Int(Seq#Index(v_4, LitInt(3))), v_6) == LitInt(0)))))));
function _module.__default.PlainOr(v_7: Seq, v_8: int, v_9: int): bool;
function _module.__default.PlainOr#canCall(v_7: Seq, v_8: int, v_9: int): bool;
function _module.__default.PlainOr#requires(v_7: Seq, v_8: int, v_9: int): bool;
axiom (forall v_7: Seq, v_8: int, v_9: int :: { _module.__default.PlainOr#requires(v_7, v_8, v_9) } (_module.__default.PlainOr#requires(v_7, v_8, v_9) == true));
axiom (forall v_7: Seq, v_8: int, v_9: int :: { _module.__default.PlainOr#requires(v_7, v_8, v_9) } (_module.__default.PlainOr#requires(v_7, v_8, v_9) ==> _module.__default.PlainOr#canCall(v_7, v_8, v_9)));
axiom (forall v_7: Seq, v_8: int, v_9: int :: { _module.__default.PlainOr(v_7, v_8, v_9) } (_module.__default.PlainOr#canCall(v_7, v_8, v_9) ==> ((!((Seq#Length(v_7) <= LitInt(3))) ==> (!((v_8 < Unbox_Int(Seq#Index(v_7, LitInt(0))))) ==> (!((v_9 < Div(Unbox_Int(Seq#Index(v_7, LitInt(1))), v_8))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_7, LitInt(2))))))) && (_module.__default.PlainOr(v_7, v_8, v_9) == (((((Seq#Length(v_7) <= LitInt(3)) || (v_8 < Unbox_Int(Seq#Index(v_7, LitInt(0))))) || (v_9 < Div(Unbox_Int(Seq#Index(v_7, LitInt(1))), v_8))) || _module.__default.P(Unbox_Int(Seq#Index(v_7, LitInt(2))))) || (Mod(Unbox_Int(Seq#Index(v_7, LitInt(3))), v_9) == LitInt(0)))))));
function _module.__default.ImpliesRight(v_10: Seq, v_11: int, v_12: int): bool;
function _module.__default.ImpliesRight#canCall(v_10: Seq, v_11: int, v_12: int): bool;
function _module.__default.ImpliesRight#requires(v_10: Seq, v_11: int, v_12: int): bool;
axiom (forall v_10: Seq, v_11: int, v_12: int :: { _module.__default.ImpliesRight#requires(v_10, v_11, v_12) } (_module.__default.ImpliesRight#requires(v_10, v_11, v_12) == true));
axiom (forall v_10: Seq, v_11: int, v_12: int :: { _module.__default.ImpliesRight#requires(v_10, v_11, v_12) } (_module.__default.ImpliesRight#requires(v_10, v_11, v_12) ==> _module.__default.ImpliesRight#canCall(v_10, v_11, v_12)));
axiom (forall v_10: Seq, v_11: int, v_12: int :: { _module.__default.ImpliesRight(v_10, v_11, v_12) } (_module.__default.ImpliesRight#canCall(v_10, v_11, v_12) ==> (((LitInt(3) < Seq#Length(v_10)) ==> ((v_11 < Unbox_Int(Seq#Index(v_10, LitInt(0)))) ==> ((v_12 < Div(Unbox_Int(Seq#Index(v_10, LitInt(1))), v_11)) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_10, LitInt(2))))))) && (_module.__default.ImpliesRight(v_10, v_11, v_12) == ((LitInt(3) < Seq#Length(v_10)) ==> ((v_11 < Unbox_Int(Seq#Index(v_10, LitInt(0)))) ==> ((v_12 < Div(Unbox_Int(Seq#Index(v_10, LitInt(1))), v_11)) ==> _module.__default.P(Unbox_Int(Seq#Index(v_10, LitInt(2)))))))))));
function _module.__default.ImpliesLeft(v_13: Seq, v_14: int, v_15: int): bool;
function _module.__default.ImpliesLeft#canCall(v_13: Seq, v_14: int, v_15: int): bool;
function _module.__default.ImpliesLeft#requires(v_13: Seq, v_14: int, v_15: int): bool;
axiom (forall v_13: Seq, v_14: int, v_15: int :: { _module.__default.ImpliesLeft#requires(v_13, v_14, v_15) } (_module.__default.ImpliesLeft#requires(v_13, v_14, v_15) == true));
axiom (forall v_13: Seq, v_14: int, v_15: int :: { _module.__default.ImpliesLeft#requires(v_13, v_14, v_15) } (_module.__default.ImpliesLeft#requires(v_13, v_14, v_15) ==> _module.__default.ImpliesLeft#canCall(v_13, v_14, v_15)));
axiom (forall v_13: Seq, v_14: int, v_15: int :: { _module.__default.ImpliesLeft(v_13, v_14, v_15) } (_module.__default.ImpliesLeft#canCall(v_13, v_14, v_15) ==> (((((LitInt(3) < Seq#Length(v_13)) ==> (v_14 < Unbox_Int(Seq#Index(v_13, LitInt(0))))) ==> (v_15 < Div(Unbox_Int(Seq#Index(v_13, LitInt(1))), v_14))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_13, LitInt(2))))) && (_module.__default.ImpliesLeft(v_13, v_14, v_15) == ((((LitInt(3) < Seq#Length(v_13)) ==> (v_14 < Unbox_Int(Seq#Index(v_13, LitInt(0))))) ==> (v_15 < Div(Unbox_Int(Seq#Index(v_13, LitInt(1))), v_14))) ==> _module.__default.P(Unbox_Int(Seq#Index(v_13, LitInt(2)))))))));
function _module.__default.ExpliesChain(v_16: Seq, v_17: int, v_18: int): bool;
function _module.__default.ExpliesChain#canCall(v_16: Seq, v_17: int, v_18: int): bool;
function _module.__default.ExpliesChain#requires(v_16: Seq, v_17: int, v_18: int): bool;
axiom (forall v_16: Seq, v_17: int, v_18: int :: { _module.__default.ExpliesChain#requires(v_16, v_17, v_18) } (_module.__default.ExpliesChain#requires(v_16, v_17, v_18) == true));
axiom (forall v_16: Seq, v_17: int, v_18: int :: { _module.__default.ExpliesChain#requires(v_16, v_17, v_18) } (_module.__default.ExpliesChain#requires(v_16, v_17, v_18) ==> _module.__default.ExpliesChain#canCall(v_16, v_17, v_18)));
axiom (forall v_16: Seq, v_17: int, v_18: int :: { _module.__default.ExpliesChain(v_16, v_17, v_18) } (_module.__default.ExpliesChain#canCall(v_16, v_17, v_18) ==> (((LitInt(3) < Seq#Length(v_16)) ==> ((v_17 < Unbox_Int(Seq#Index(v_16, LitInt(0)))) ==> ((v_18 < Div(Unbox_Int(Seq#Index(v_16, LitInt(1))), v_17)) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_16, LitInt(2))))))) && (_module.__default.ExpliesChain(v_16, v_17, v_18) == ((LitInt(3) < Seq#Length(v_16)) ==> ((v_17 < Unbox_Int(Seq#Index(v_16, LitInt(0)))) ==> ((v_18 < Div(Unbox_Int(Seq#Index(v_16, LitInt(1))), v_17)) ==> _module.__default.P(Unbox_Int(Seq#Index(v_16, LitInt(2)))))))))));
function _module.__default.ExpliesNested(v_19: Seq, v_20: int, v_21: int): bool;
function _module.__default.ExpliesNested#canCall(v_19: Seq, v_20: int, v_21: int): bool;
function _module.__default.ExpliesNested#requires(v_19: Seq, v_20: int, v_21: int): bool;
axiom (forall v_19: Seq, v_20: int, v_21: int :: { _module.__default.ExpliesNested#requires(v_19, v_20, v_21) } (_module.__default.ExpliesNested#requires(v_19, v_20, v_21) == true));
axiom (forall v_19: Seq, v_20: int, v_21: int :: { _module.__default.ExpliesNested#requires(v_19, v_20, v_21) } (_module.__default.ExpliesNested#requires(v_19, v_20, v_21) ==> _module.__default.ExpliesNested#canCall(v_19, v_20, v_21)));
axiom (forall v_19: Seq, v_20: int, v_21: int :: { _module.__default.ExpliesNested(v_19, v_20, v_21) } (_module.__default.ExpliesNested#canCall(v_19, v_20, v_21) ==> ((((((v_20 < Unbox_Int(Seq#Index(v_19, LitInt(0)))) && (LitInt(3) < Seq#Length(v_19))) && (LitInt(0) < v_20)) ==> (v_21 < Div(Unbox_Int(Seq#Index(v_19, LitInt(1))), v_20))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_19, LitInt(2))))) && (_module.__default.ExpliesNested(v_19, v_20, v_21) == (((((v_20 < Unbox_Int(Seq#Index(v_19, LitInt(0)))) && (LitInt(3) < Seq#Length(v_19))) && (LitInt(0) < v_20)) ==> (v_21 < Div(Unbox_Int(Seq#Index(v_19, LitInt(1))), v_20))) ==> _module.__default.P(Unbox_Int(Seq#Index(v_19, LitInt(2)))))))));
function _module.__default.Mixed(v_22: Seq, v_23: int, v_24: int): bool;
function _module.__default.Mixed#canCall(v_22: Seq, v_23: int, v_24: int): bool;
function _module.__default.Mixed#requires(v_22: Seq, v_23: int, v_24: int): bool;
axiom (forall v_22: Seq, v_23: int, v_24: int :: { _module.__default.Mixed#requires(v_22, v_23, v_24) } (_module.__default.Mixed#requires(v_22, v_23, v_24) == true));
axiom (forall v_22: Seq, v_23: int, v_24: int :: { _module.__default.Mixed#requires(v_22, v_23, v_24) } (_module.__default.Mixed#requires(v_22, v_23, v_24) ==> _module.__default.Mixed#canCall(v_22, v_23, v_24)));
axiom (forall v_22: Seq, v_23: int, v_24: int :: { _module.__default.Mixed(v_22, v_23, v_24) } (_module.__default.Mixed#canCall(v_22, v_23, v_24) ==> (((((LitInt(3) < Seq#Length(v_22)) && (v_23 < Unbox_Int(Seq#Index(v_22, LitInt(0))))) || (v_24 < Div(Unbox_Int(Seq#Index(v_22, LitInt(1))), v_23))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_22, LitInt(2))))) && (_module.__default.Mixed(v_22, v_23, v_24) == (((((LitInt(3) < Seq#Length(v_22)) && (v_23 < Unbox_Int(Seq#Index(v_22, LitInt(0))))) || (v_24 < Div(Unbox_Int(Seq#Index(v_22, LitInt(1))), v_23))) && (_module.__default.P(Unbox_Int(Seq#Index(v_22, LitInt(2)))) || (LitInt(0) < Unbox_Int(Seq#Index(v_22, LitInt(3)))))) ==> (Mod(Unbox_Int(Seq#Index(v_22, LitInt(1))), v_24) == LitInt(0)))))));
function _module.__default.Literals(v_25: Seq, v_26: int): bool;
function _module.__default.Literals#canCall(v_25: Seq, v_26: int): bool;
function _module.__default.Literals#requires(v_25: Seq, v_26: int): bool;
axiom (forall v_25: Seq, v_26: int :: { _module.__default.Literals#requires(v_25, v_26) } (_module.__default.Literals#requires(v_25, v_26) == true));
axiom (forall v_25: Seq, v_26: int :: { _module.__default.Literals#requires(v_25, v_26) } (_module.__default.Literals#requires(v_25, v_26) ==> _module.__default.Literals#canCall(v_25, v_26)));
axiom (forall v_25: Seq, v_26: int :: { _module.__default.Literals(v_25, v_26) } (_module.__default.Literals#canCall(v_25, v_26) ==> (_module.__default.Literals(v_25, v_26) == (((((v_26 < Unbox_Int(Seq#Index(v_25, LitInt(0)))) && (v_26 < Unbox_Int(Seq#Index(v_25, LitInt(1))))) || (LitInt(0) < Div(Unbox_Int(Seq#Index(v_25, LitInt(2))), v_26))) || (LitInt(0) < Unbox_Int(Seq#Index(v_25, LitInt(3))))) || (LitInt(0) < Unbox_Int(Seq#Index(v_25, LitInt(4))))))));
function _module.__default.LiteralImplies(v_27: Seq, v_28: int): bool;
function _module.__default.LiteralImplies#canCall(v_27: Seq, v_28: int): bool;
function _module.__default.LiteralImplies#requires(v_27: Seq, v_28: int): bool;
axiom (forall v_27: Seq, v_28: int :: { _module.__default.LiteralImplies#requires(v_27, v_28) } (_module.__default.LiteralImplies#requires(v_27, v_28) == true));
axiom (forall v_27: Seq, v_28: int :: { _module.__default.LiteralImplies#requires(v_27, v_28) } (_module.__default.LiteralImplies#requires(v_27, v_28) ==> _module.__default.LiteralImplies#canCall(v_27, v_28)));
axiom (forall v_27: Seq, v_28: int :: { _module.__default.LiteralImplies(v_27, v_28) } (_module.__default.LiteralImplies#canCall(v_27, v_28) ==> ((((v_28 < Unbox_Int(Seq#Index(v_27, LitInt(0)))) ==> (v_28 < Unbox_Int(Seq#Index(v_27, LitInt(1))))) ==> ((LitInt(0) < Div(Unbox_Int(Seq#Index(v_27, LitInt(2))), v_28)) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_27, LitInt(3)))))) && (_module.__default.LiteralImplies(v_27, v_28) == ((((v_28 < Unbox_Int(Seq#Index(v_27, LitInt(0)))) ==> (v_28 < Unbox_Int(Seq#Index(v_27, LitInt(1))))) && (LitInt(0) < Div(Unbox_Int(Seq#Index(v_27, LitInt(2))), v_28))) && _module.__default.P(Unbox_Int(Seq#Index(v_27, LitInt(3)))))))));
function _module.__default.NegatedSpine(v_29: Seq, v_30: int): bool;
function _module.__default.NegatedSpine#canCall(v_29: Seq, v_30: int): bool;
function _module.__default.NegatedSpine#requires(v_29: Seq, v_30: int): bool;
axiom (forall v_29: Seq, v_30: int :: { _module.__default.NegatedSpine#requires(v_29, v_30) } (_module.__default.NegatedSpine#requires(v_29, v_30) == true));
axiom (forall v_29: Seq, v_30: int :: { _module.__default.NegatedSpine#requires(v_29, v_30) } (_module.__default.NegatedSpine#requires(v_29, v_30) ==> _module.__default.NegatedSpine#canCall(v_29, v_30)));
axiom (forall v_29: Seq, v_30: int :: { _module.__default.NegatedSpine(v_29, v_30) } (_module.__default.NegatedSpine#canCall(v_29, v_30) ==> (((v_30 < Unbox_Int(Seq#Index(v_29, LitInt(0)))) ==> ((v_30 < Unbox_Int(Seq#Index(v_29, LitInt(1)))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_29, LitInt(2)))))) && (_module.__default.NegatedSpine(v_29, v_30) == (((!((v_30 < Unbox_Int(Seq#Index(v_29, LitInt(0))))) || !((v_30 < Unbox_Int(Seq#Index(v_29, LitInt(1)))))) || !(_module.__default.P(Unbox_Int(Seq#Index(v_29, LitInt(2)))))) || (LitInt(0) < Unbox_Int(Seq#Index(v_29, LitInt(3)))))))));
function _module.__default.Quantified(v_31: Seq, v_32: int, v_33: int): bool;
function _module.__default.Quantified#canCall(v_31: Seq, v_32: int, v_33: int): bool;
function _module.__default.Quantified#requires(v_31: Seq, v_32: int, v_33: int): bool;
axiom (forall v_31: Seq, v_32: int, v_33: int :: { _module.__default.Quantified#requires(v_31, v_32, v_33) } (_module.__default.Quantified#requires(v_31, v_32, v_33) == true));
axiom (forall v_31: Seq, v_32: int, v_33: int :: { _module.__default.Quantified#requires(v_31, v_32, v_33) } (_module.__default.Quantified#requires(v_31, v_32, v_33) ==> _module.__default.Quantified#canCall(v_31, v_32, v_33)));
axiom (forall v_31: Seq, v_32: int, v_33: int :: { _module.__default.Quantified(v_31, v_32, v_33) } (_module.__default.Quantified#canCall(v_31, v_32, v_33) ==> (((LitInt(3) < Seq#Length(v_31)) ==> ((forall q_96: int :: { Seq#Index(v_31, q_96) } (((LitInt(0) <= q_96) && (q_96 < Seq#Length(v_31))) ==> (v_33 < Div(Unbox_Int(Seq#Index(v_31, q_96)), v_32)))) ==> ((v_32 < Unbox_Int(Seq#Index(v_31, LitInt(0)))) ==> ((exists q_97: int :: { Seq#Index(v_31, q_97) } (((LitInt(0) <= q_97) && (q_97 < Seq#Length(v_31))) && (Mod(Unbox_Int(Seq#Index(v_31, q_97)), v_32) == LitInt(0)))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_31, LitInt(1)))))))) && (_module.__default.Quantified(v_31, v_32, v_33) == ((((((LitInt(3) < Seq#Length(v_31)) && (forall q_96: int :: { Seq#Index(v_31, q_96) } (((LitInt(0) <= q_96) && (q_96 < Seq#Length(v_31))) ==> (v_33 < Div(Unbox_Int(Seq#Index(v_31, q_96)), v_32))))) && (v_32 < Unbox_Int(Seq#Index(v_31, LitInt(0))))) && (exists q_97: int :: { Seq#Index(v_31, q_97) } (((LitInt(0) <= q_97) && (q_97 < Seq#Length(v_31))) && (Mod(Unbox_Int(Seq#Index(v_31, q_97)), v_32) == LitInt(0))))) && _module.__default.P(Unbox_Int(Seq#Index(v_31, LitInt(1))))) && (LitInt(0) < Div(Unbox_Int(Seq#Index(v_31, LitInt(2))), v_33)))))));
function _module.__default.QuantifiedOr(v_34: Seq, v_35: int, v_36: int): bool;
function _module.__default.QuantifiedOr#canCall(v_34: Seq, v_35: int, v_36: int): bool;
function _module.__default.QuantifiedOr#requires(v_34: Seq, v_35: int, v_36: int): bool;
axiom (forall v_34: Seq, v_35: int, v_36: int :: { _module.__default.QuantifiedOr#requires(v_34, v_35, v_36) } (_module.__default.QuantifiedOr#requires(v_34, v_35, v_36) == true));
axiom (forall v_34: Seq, v_35: int, v_36: int :: { _module.__default.QuantifiedOr#requires(v_34, v_35, v_36) } (_module.__default.QuantifiedOr#requires(v_34, v_35, v_36) ==> _module.__default.QuantifiedOr#canCall(v_34, v_35, v_36)));
axiom (forall v_34: Seq, v_35: int, v_36: int :: { _module.__default.QuantifiedOr(v_34, v_35, v_36) } (_module.__default.QuantifiedOr#canCall(v_34, v_35, v_36) ==> ((!((exists q_98: int :: { Seq#Index(v_34, q_98) } (((LitInt(0) <= q_98) && (q_98 < Seq#Length(v_34))) && (Mod(Unbox_Int(Seq#Index(v_34, q_98)), v_35) == LitInt(0))))) ==> (!((v_35 < Unbox_Int(Seq#Index(v_34, LitInt(0))))) ==> (!((forall q_99: int :: { Seq#Index(v_34, q_99) } (((LitInt(0) <= q_99) && (q_99 < Seq#Length(v_34))) ==> (v_36 < Div(Unbox_Int(Seq#Index(v_34, q_99)), v_35))))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_34, LitInt(1))))))) && (_module.__default.QuantifiedOr(v_34, v_35, v_36) == ((((exists q_98: int :: { Seq#Index(v_34, q_98) } (((LitInt(0) <= q_98) && (q_98 < Seq#Length(v_34))) && (Mod(Unbox_Int(Seq#Index(v_34, q_98)), v_35) == LitInt(0)))) || (v_35 < Unbox_Int(Seq#Index(v_34, LitInt(0))))) || (forall q_99: int :: { Seq#Index(v_34, q_99) } (((LitInt(0) <= q_99) && (q_99 < Seq#Length(v_34))) ==> (v_36 < Div(Unbox_Int(Seq#Index(v_34, q_99)), v_35))))) || _module.__default.P(Unbox_Int(Seq#Index(v_34, LitInt(1)))))))));
function _module.__default.Lets(v_37: Seq, v_38: int, v_39: int): bool;
function _module.__default.Lets#canCall(v_37: Seq, v_38: int, v_39: int): bool;
function _module.__default.Lets#requires(v_37: Seq, v_38: int, v_39: int): bool;
axiom (forall v_37: Seq, v_38: int, v_39: int :: { _module.__default.Lets#requires(v_37, v_38, v_39) } (_module.__default.Lets#requires(v_37, v_38, v_39) == true));
axiom (forall v_37: Seq, v_38: int, v_39: int :: { _module.__default.Lets#requires(v_37, v_38, v_39) } (_module.__default.Lets#requires(v_37, v_38, v_39) ==> _module.__default.Lets#canCall(v_37, v_38, v_39)));
axiom (forall v_37: Seq, v_38: int, v_39: int :: { _module.__default.Lets(v_37, v_38, v_39) } (_module.__default.Lets#canCall(v_37, v_38, v_39) ==> (((var let_100 := Unbox_Int(Seq#Index(v_37, LitInt(0))); (LitInt(0) < Div(let_100, v_38))) ==> ((v_38 < Unbox_Int(Seq#Index(v_37, LitInt(1)))) ==> ((var let_101 := Unbox_Int(Seq#Index(v_37, LitInt(2))), let_102 := v_39; (LitInt(0) < Div(let_101, let_102))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_37, LitInt(3))))))) && (_module.__default.Lets(v_37, v_38, v_39) == (((((var let_100 := Unbox_Int(Seq#Index(v_37, LitInt(0))); (LitInt(0) < Div(let_100, v_38))) && (v_38 < Unbox_Int(Seq#Index(v_37, LitInt(1))))) && (var let_101 := Unbox_Int(Seq#Index(v_37, LitInt(2))), let_102 := v_39; (LitInt(0) < Div(let_101, let_102)))) && _module.__default.P(Unbox_Int(Seq#Index(v_37, LitInt(3))))) && (LitInt(0) < Unbox_Int(Seq#Index(v_37, LitInt(4)))))))));
function _module.__default.SuchThatFirst(v_40: Seq, v_41: int): bool;
function _module.__default.SuchThatFirst#canCall(v_40: Seq, v_41: int): bool;
function _module.__default.SuchThatFirst#requires(v_40: Seq, v_41: int): bool;
axiom (forall v_40: Seq, v_41: int :: { _module.__default.SuchThatFirst#requires(v_40, v_41) } (_module.__default.SuchThatFirst#requires(v_40, v_41) == true));
axiom (forall v_40: Seq, v_41: int :: { _module.__default.SuchThatFirst#requires(v_40, v_41) } (_module.__default.SuchThatFirst#requires(v_40, v_41) ==> _module.__default.SuchThatFirst#canCall(v_40, v_41)));
function LetST_12(lc_0: int): int;
axiom (forall lc_0: int :: { LetST_12(lc_0) } (((lc_0 < (lc_0 + 1)) || ((lc_0 < 0) || (exists $st_103: int :: (lc_0 < $st_103)))) ==> (lc_0 < LetST_12(lc_0))));
axiom (forall v_40: Seq, v_41: int :: { _module.__default.SuchThatFirst(v_40, v_41) } (_module.__default.SuchThatFirst#canCall(v_40, v_41) ==> (((LitInt(0) < Div(LetST_12(v_41), v_41)) ==> ((v_41 < Unbox_Int(Seq#Index(v_40, LitInt(1)))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_40, LitInt(2)))))) && (_module.__default.SuchThatFirst(v_40, v_41) == ((((LitInt(0) < Div(LetST_12(v_41), v_41)) && (v_41 < Unbox_Int(Seq#Index(v_40, LitInt(1))))) && _module.__default.P(Unbox_Int(Seq#Index(v_40, LitInt(2))))) && (LitInt(0) < Div(Unbox_Int(Seq#Index(v_40, LitInt(3))), v_41)))))));
function LetST_13(lc_0: int): int;
axiom (forall lc_0: int :: { LetST_13(lc_0) } (((lc_0 < (lc_0 + 1)) || ((lc_0 < 0) || (exists $st_103: int :: (lc_0 < $st_103)))) ==> (lc_0 < LetST_13(lc_0))));
function LetST_14(lc_0: int): int;
axiom (forall lc_0: int :: { LetST_14(lc_0) } (((lc_0 < (lc_0 + 1)) || ((lc_0 < 0) || (exists $st_103: int :: (lc_0 < $st_103)))) ==> (lc_0 < LetST_14(lc_0))));
function LetST_16(lc_0: int): int;
axiom (forall lc_0: int :: { LetST_16(lc_0) } (((lc_0 < (lc_0 + 1)) || ((lc_0 < 0) || (exists $st_103: int :: (lc_0 < $st_103)))) ==> (lc_0 < LetST_16(lc_0))));
function LetST_17(lc_0: int): int;
axiom (forall lc_0: int :: { LetST_17(lc_0) } (((lc_0 < (lc_0 + 1)) || ((lc_0 < 0) || (exists $st_103: int :: (lc_0 < $st_103)))) ==> (lc_0 < LetST_17(lc_0))));
function _module.__default.SuchThatMiddle(v_42: Seq, v_43: int): bool;
function _module.__default.SuchThatMiddle#canCall(v_42: Seq, v_43: int): bool;
function _module.__default.SuchThatMiddle#requires(v_42: Seq, v_43: int): bool;
axiom (forall v_42: Seq, v_43: int :: { _module.__default.SuchThatMiddle#requires(v_42, v_43) } (_module.__default.SuchThatMiddle#requires(v_42, v_43) == true));
axiom (forall v_42: Seq, v_43: int :: { _module.__default.SuchThatMiddle#requires(v_42, v_43) } (_module.__default.SuchThatMiddle#requires(v_42, v_43) ==> _module.__default.SuchThatMiddle#canCall(v_42, v_43)));
function LetST_18(lc_0: int): int;
axiom (forall lc_0: int :: { LetST_18(lc_0) } (((lc_0 < (lc_0 + 1)) || ((lc_0 < 0) || (exists $st_104: int :: (lc_0 < $st_104)))) ==> (lc_0 < LetST_18(lc_0))));
axiom (forall v_42: Seq, v_43: int :: { _module.__default.SuchThatMiddle(v_42, v_43) } (_module.__default.SuchThatMiddle#canCall(v_42, v_43) ==> (((v_43 < Unbox_Int(Seq#Index(v_42, LitInt(0)))) ==> ((v_43 < Unbox_Int(Seq#Index(v_42, LitInt(1)))) ==> ((LitInt(0) < Div(LetST_18(v_43), v_43)) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_42, LitInt(2))))))) && (_module.__default.SuchThatMiddle(v_42, v_43) == (((((v_43 < Unbox_Int(Seq#Index(v_42, LitInt(0)))) && (v_43 < Unbox_Int(Seq#Index(v_42, LitInt(1))))) && (LitInt(0) < Div(LetST_18(v_43), v_43))) && _module.__default.P(Unbox_Int(Seq#Index(v_42, LitInt(2))))) && (LitInt(0) < Div(Unbox_Int(Seq#Index(v_42, LitInt(3))), v_43)))))));
function LetST_19(lc_0: int): int;
axiom (forall lc_0: int :: { LetST_19(lc_0) } (((lc_0 < (lc_0 + 1)) || ((lc_0 < 0) || (exists $st_104: int :: (lc_0 < $st_104)))) ==> (lc_0 < LetST_19(lc_0))));
function LetST_21(lc_0: int): int;
axiom (forall lc_0: int :: { LetST_21(lc_0) } (((lc_0 < (lc_0 + 1)) || ((lc_0 < 0) || (exists $st_104: int :: (lc_0 < $st_104)))) ==> (lc_0 < LetST_21(lc_0))));
function LetST_22(lc_0: int): int;
axiom (forall lc_0: int :: { LetST_22(lc_0) } (((lc_0 < (lc_0 + 1)) || ((lc_0 < 0) || (exists $st_104: int :: (lc_0 < $st_104)))) ==> (lc_0 < LetST_22(lc_0))));
function _module.__default.SuchThatLast(v_44: Seq, v_45: int): bool;
function _module.__default.SuchThatLast#canCall(v_44: Seq, v_45: int): bool;
function _module.__default.SuchThatLast#requires(v_44: Seq, v_45: int): bool;
axiom (forall v_44: Seq, v_45: int :: { _module.__default.SuchThatLast#requires(v_44, v_45) } (_module.__default.SuchThatLast#requires(v_44, v_45) == true));
axiom (forall v_44: Seq, v_45: int :: { _module.__default.SuchThatLast#requires(v_44, v_45) } (_module.__default.SuchThatLast#requires(v_44, v_45) ==> _module.__default.SuchThatLast#canCall(v_44, v_45)));
function LetST_23(lc_0: int): int;
axiom (forall lc_0: int :: { LetST_23(lc_0) } (((lc_0 < (lc_0 + 1)) || ((lc_0 < 0) || (exists $st_105: int :: (lc_0 < $st_105)))) ==> (lc_0 < LetST_23(lc_0))));
axiom (forall v_44: Seq, v_45: int :: { _module.__default.SuchThatLast(v_44, v_45) } (_module.__default.SuchThatLast#canCall(v_44, v_45) ==> ((!((v_45 < Unbox_Int(Seq#Index(v_44, LitInt(0))))) ==> (!((v_45 < Unbox_Int(Seq#Index(v_44, LitInt(1))))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_44, LitInt(2)))))) && (_module.__default.SuchThatLast(v_44, v_45) == ((((v_45 < Unbox_Int(Seq#Index(v_44, LitInt(0)))) || (v_45 < Unbox_Int(Seq#Index(v_44, LitInt(1))))) || _module.__default.P(Unbox_Int(Seq#Index(v_44, LitInt(2))))) || (LitInt(0) < Div(LetST_23(v_45), v_45)))))));
function LetST_25(lc_0: int): int;
axiom (forall lc_0: int :: { LetST_25(lc_0) } (((lc_0 < (lc_0 + 1)) || ((lc_0 < 0) || (exists $st_105: int :: (lc_0 < $st_105)))) ==> (lc_0 < LetST_25(lc_0))));
function _module.__default.CompFirst(v_46: Seq, v_47: int): bool;
function _module.__default.CompFirst#canCall(v_46: Seq, v_47: int): bool;
function _module.__default.CompFirst#requires(v_46: Seq, v_47: int): bool;
axiom (forall v_46: Seq, v_47: int :: { _module.__default.CompFirst#requires(v_46, v_47) } (_module.__default.CompFirst#requires(v_46, v_47) == true));
axiom (forall v_46: Seq, v_47: int :: { _module.__default.CompFirst#requires(v_46, v_47) } (_module.__default.CompFirst#requires(v_46, v_47) ==> _module.__default.CompFirst#canCall(v_46, v_47)));
function Comp_26(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_26(cc_0)[cx] } (Comp_26(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
axiom (forall v_46: Seq, v_47: int :: { _module.__default.CompFirst(v_46, v_47) } (_module.__default.CompFirst#canCall(v_46, v_47) ==> (((LitInt(0) < Set#Card(Comp_26(v_47))) ==> ((v_47 < Unbox_Int(Seq#Index(v_46, LitInt(1)))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_46, LitInt(2)))))) && (_module.__default.CompFirst(v_46, v_47) == ((((LitInt(0) < Set#Card(Comp_26(v_47))) && (v_47 < Unbox_Int(Seq#Index(v_46, LitInt(1))))) && _module.__default.P(Unbox_Int(Seq#Index(v_46, LitInt(2))))) && (LitInt(0) < Div(Unbox_Int(Seq#Index(v_46, LitInt(3))), v_47)))))));
function Comp_27(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_27(cc_0)[cx] } (Comp_27(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
function Comp_28(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_28(cc_0)[cx] } (Comp_28(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
function Comp_30(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_30(cc_0)[cx] } (Comp_30(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
function Comp_31(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_31(cc_0)[cx] } (Comp_31(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
function _module.__default.CompMiddle(v_48: Seq, v_49: int): bool;
function _module.__default.CompMiddle#canCall(v_48: Seq, v_49: int): bool;
function _module.__default.CompMiddle#requires(v_48: Seq, v_49: int): bool;
axiom (forall v_48: Seq, v_49: int :: { _module.__default.CompMiddle#requires(v_48, v_49) } (_module.__default.CompMiddle#requires(v_48, v_49) == true));
axiom (forall v_48: Seq, v_49: int :: { _module.__default.CompMiddle#requires(v_48, v_49) } (_module.__default.CompMiddle#requires(v_48, v_49) ==> _module.__default.CompMiddle#canCall(v_48, v_49)));
function Comp_32(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_32(cc_0)[cx] } (Comp_32(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
axiom (forall v_48: Seq, v_49: int :: { _module.__default.CompMiddle(v_48, v_49) } (_module.__default.CompMiddle#canCall(v_48, v_49) ==> (((v_49 < Unbox_Int(Seq#Index(v_48, LitInt(0)))) ==> ((LitInt(0) < Set#Card(Comp_32(v_49))) ==> ((v_49 < Unbox_Int(Seq#Index(v_48, LitInt(1)))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_48, LitInt(2))))))) && (_module.__default.CompMiddle(v_48, v_49) == (((((v_49 < Unbox_Int(Seq#Index(v_48, LitInt(0)))) && (LitInt(0) < Set#Card(Comp_32(v_49)))) && (v_49 < Unbox_Int(Seq#Index(v_48, LitInt(1))))) && _module.__default.P(Unbox_Int(Seq#Index(v_48, LitInt(2))))) && (LitInt(0) < Div(Unbox_Int(Seq#Index(v_48, LitInt(3))), v_49)))))));
function Comp_33(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_33(cc_0)[cx] } (Comp_33(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
function Comp_34(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_34(cc_0)[cx] } (Comp_34(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
function Comp_36(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_36(cc_0)[cx] } (Comp_36(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
function Comp_37(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_37(cc_0)[cx] } (Comp_37(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
function _module.__default.CompLast(v_50: Seq, v_51: int): bool;
function _module.__default.CompLast#canCall(v_50: Seq, v_51: int): bool;
function _module.__default.CompLast#requires(v_50: Seq, v_51: int): bool;
axiom (forall v_50: Seq, v_51: int :: { _module.__default.CompLast#requires(v_50, v_51) } (_module.__default.CompLast#requires(v_50, v_51) == true));
axiom (forall v_50: Seq, v_51: int :: { _module.__default.CompLast#requires(v_50, v_51) } (_module.__default.CompLast#requires(v_50, v_51) ==> _module.__default.CompLast#canCall(v_50, v_51)));
function Comp_38(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_38(cc_0)[cx] } (Comp_38(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
axiom (forall v_50: Seq, v_51: int :: { _module.__default.CompLast(v_50, v_51) } (_module.__default.CompLast#canCall(v_50, v_51) ==> ((((v_51 < Unbox_Int(Seq#Index(v_50, LitInt(0)))) ==> (v_51 < Unbox_Int(Seq#Index(v_50, LitInt(1))))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_50, LitInt(2))))) && (_module.__default.CompLast(v_50, v_51) == ((((v_51 < Unbox_Int(Seq#Index(v_50, LitInt(0)))) ==> (v_51 < Unbox_Int(Seq#Index(v_50, LitInt(1))))) && _module.__default.P(Unbox_Int(Seq#Index(v_50, LitInt(2))))) && (LitInt(0) < Set#Card(Comp_38(v_51))))))));
function Comp_40(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_40(cc_0)[cx] } (Comp_40(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
function _module.__default.MapAndSeqComp(v_52: Seq, v_53: int): bool;
function _module.__default.MapAndSeqComp#canCall(v_52: Seq, v_53: int): bool;
function _module.__default.MapAndSeqComp#requires(v_52: Seq, v_53: int): bool;
axiom (forall v_52: Seq, v_53: int :: { _module.__default.MapAndSeqComp#requires(v_52, v_53) } (_module.__default.MapAndSeqComp#requires(v_52, v_53) == true));
axiom (forall v_52: Seq, v_53: int :: { _module.__default.MapAndSeqComp#requires(v_52, v_53) } (_module.__default.MapAndSeqComp#requires(v_52, v_53) ==> _module.__default.MapAndSeqComp#canCall(v_52, v_53)));
function Comp_41(cc_0: int): Map;
axiom (forall cc_0: int :: { Comp_41(cc_0) } $IsMap(Comp_41(cc_0)));
axiom (forall cc_0: int, cx: Box :: { Map#Domain(Comp_41(cc_0))[cx] } (Map#Domain(Comp_41(cc_0))[cx] <==> ((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10)))));
axiom (forall cc_0: int, cx: Box :: { Map#Elements(Comp_41(cc_0))[cx] } (Map#Domain(Comp_41(cc_0))[cx] ==> (Map#Elements(Comp_41(cc_0))[cx] == Box_Int((Unbox_Int(cx) + cc_0)))));
function SeqGen_42(n_len: int, sc_0: int): Seq;
axiom (forall n_len: int, sc_0: int :: { Seq#Length(SeqGen_42(n_len, sc_0)) } ((0 <= n_len) ==> (Seq#Length(SeqGen_42(n_len, sc_0)) == n_len)));
axiom (forall n_len: int, sc_0: int, idx_i: int :: { Seq#Index(SeqGen_42(n_len, sc_0), idx_i) } (((0 <= idx_i) && (idx_i < n_len)) ==> (Seq#Index(SeqGen_42(n_len, sc_0), idx_i) == Box_Int((idx_i + sc_0)))));
axiom (forall v_52: Seq, v_53: int :: { _module.__default.MapAndSeqComp(v_52, v_53) } (_module.__default.MapAndSeqComp#canCall(v_52, v_53) ==> (((v_53 < Unbox_Int(Seq#Index(v_52, LitInt(0)))) ==> ((LitInt(0) < Unbox_Int(Map#Elements(Comp_41(v_53))[Box_Int(LitInt(3))])) ==> ((v_53 < Unbox_Int(Seq#Index(v_52, LitInt(1)))) ==> ((LitInt(0) < Unbox_Int(Seq#Index(SeqGen_42(LitInt(5), v_53), LitInt(2)))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_52, LitInt(2)))))))) && (_module.__default.MapAndSeqComp(v_52, v_53) == ((((((v_53 < Unbox_Int(Seq#Index(v_52, LitInt(0)))) && (LitInt(0) < Unbox_Int(Map#Elements(Comp_41(v_53))[Box_Int(LitInt(3))]))) && (v_53 < Unbox_Int(Seq#Index(v_52, LitInt(1))))) && (LitInt(0) < Unbox_Int(Seq#Index(SeqGen_42(LitInt(5), v_53), LitInt(2))))) && _module.__default.P(Unbox_Int(Seq#Index(v_52, LitInt(2))))) && (LitInt(0) < Div(Unbox_Int(Seq#Index(v_52, LitInt(3))), v_53)))))));
function Comp_43(cc_0: int): Map;
axiom (forall cc_0: int :: { Comp_43(cc_0) } $IsMap(Comp_43(cc_0)));
axiom (forall cc_0: int, cx: Box :: { Map#Domain(Comp_43(cc_0))[cx] } (Map#Domain(Comp_43(cc_0))[cx] <==> ((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10)))));
axiom (forall cc_0: int, cx: Box :: { Map#Elements(Comp_43(cc_0))[cx] } (Map#Domain(Comp_43(cc_0))[cx] ==> (Map#Elements(Comp_43(cc_0))[cx] == Box_Int((Unbox_Int(cx) + cc_0)))));
function Comp_44(cc_0: int): Map;
axiom (forall cc_0: int :: { Comp_44(cc_0) } $IsMap(Comp_44(cc_0)));
axiom (forall cc_0: int, cx: Box :: { Map#Domain(Comp_44(cc_0))[cx] } (Map#Domain(Comp_44(cc_0))[cx] <==> ((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10)))));
axiom (forall cc_0: int, cx: Box :: { Map#Elements(Comp_44(cc_0))[cx] } (Map#Domain(Comp_44(cc_0))[cx] ==> (Map#Elements(Comp_44(cc_0))[cx] == Box_Int((Unbox_Int(cx) + cc_0)))));
function Comp_45(cc_0: int): Map;
axiom (forall cc_0: int :: { Comp_45(cc_0) } $IsMap(Comp_45(cc_0)));
axiom (forall cc_0: int, cx: Box :: { Map#Domain(Comp_45(cc_0))[cx] } (Map#Domain(Comp_45(cc_0))[cx] <==> ((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10)))));
axiom (forall cc_0: int, cx: Box :: { Map#Elements(Comp_45(cc_0))[cx] } (Map#Domain(Comp_45(cc_0))[cx] ==> (Map#Elements(Comp_45(cc_0))[cx] == Box_Int((Unbox_Int(cx) + cc_0)))));
function LambdaHandle_46(c_0: int): HandleType;
function Requires#1(h: HandleType, a0: Box): bool;
axiom (forall c_0: int, la_0: Box :: { Apply#1(LambdaHandle_46(c_0), la_0) } (Apply#1(LambdaHandle_46(c_0), la_0) == Box_Int((Unbox_Int(la_0) + c_0))));
axiom (forall c_0: int, la_0: Box :: { Requires#1(LambdaHandle_46(c_0), la_0) } Requires#1(LambdaHandle_46(c_0), la_0));
function Reads#1(h: HandleType, a0: Box): [Box]bool;
axiom (forall c_0: int, la_0: Box :: { Reads#1(LambdaHandle_46(c_0), la_0) } (Reads#1(LambdaHandle_46(c_0), la_0) == Set#Empty()));
function Comp_47(cc_0: int): Map;
axiom (forall cc_0: int :: { Comp_47(cc_0) } $IsMap(Comp_47(cc_0)));
axiom (forall cc_0: int, cx: Box :: { Map#Domain(Comp_47(cc_0))[cx] } (Map#Domain(Comp_47(cc_0))[cx] <==> ((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10)))));
axiom (forall cc_0: int, cx: Box :: { Map#Elements(Comp_47(cc_0))[cx] } (Map#Domain(Comp_47(cc_0))[cx] ==> (Map#Elements(Comp_47(cc_0))[cx] == Box_Int((Unbox_Int(cx) + cc_0)))));
function Comp_49(cc_0: int): Map;
axiom (forall cc_0: int :: { Comp_49(cc_0) } $IsMap(Comp_49(cc_0)));
axiom (forall cc_0: int, cx: Box :: { Map#Domain(Comp_49(cc_0))[cx] } (Map#Domain(Comp_49(cc_0))[cx] <==> ((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10)))));
axiom (forall cc_0: int, cx: Box :: { Map#Elements(Comp_49(cc_0))[cx] } (Map#Domain(Comp_49(cc_0))[cx] ==> (Map#Elements(Comp_49(cc_0))[cx] == Box_Int((Unbox_Int(cx) + cc_0)))));
function Comp_50(cc_0: int): Map;
axiom (forall cc_0: int :: { Comp_50(cc_0) } $IsMap(Comp_50(cc_0)));
axiom (forall cc_0: int, cx: Box :: { Map#Domain(Comp_50(cc_0))[cx] } (Map#Domain(Comp_50(cc_0))[cx] <==> ((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10)))));
axiom (forall cc_0: int, cx: Box :: { Map#Elements(Comp_50(cc_0))[cx] } (Map#Domain(Comp_50(cc_0))[cx] ==> (Map#Elements(Comp_50(cc_0))[cx] == Box_Int((Unbox_Int(cx) + cc_0)))));
function _module.__default.LambdaFirst(v_54: Seq, v_55: int): bool;
function _module.__default.LambdaFirst#canCall(v_54: Seq, v_55: int): bool;
function _module.__default.LambdaFirst#requires(v_54: Seq, v_55: int): bool;
axiom (forall v_54: Seq, v_55: int :: { _module.__default.LambdaFirst#requires(v_54, v_55) } (_module.__default.LambdaFirst#requires(v_54, v_55) == true));
axiom (forall v_54: Seq, v_55: int :: { _module.__default.LambdaFirst#requires(v_54, v_55) } (_module.__default.LambdaFirst#requires(v_54, v_55) ==> _module.__default.LambdaFirst#canCall(v_54, v_55)));
axiom (forall v_54: Seq, v_55: int :: { _module.__default.LambdaFirst(v_54, v_55) } (_module.__default.LambdaFirst#canCall(v_54, v_55) ==> ((Requires#1(LambdaHandle_46(v_55), Box_Int(LitInt(3))) && ((LitInt(0) < Unbox_Int(Apply#1(LambdaHandle_46(v_55), Box_Int(LitInt(3))))) ==> ((v_55 < Unbox_Int(Seq#Index(v_54, LitInt(1)))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_54, LitInt(2))))))) && (_module.__default.LambdaFirst(v_54, v_55) == ((((LitInt(0) < Unbox_Int(Apply#1(LambdaHandle_46(v_55), Box_Int(LitInt(3))))) && (v_55 < Unbox_Int(Seq#Index(v_54, LitInt(1))))) && _module.__default.P(Unbox_Int(Seq#Index(v_54, LitInt(2))))) && (LitInt(0) < Div(Unbox_Int(Seq#Index(v_54, LitInt(3))), v_55)))))));
function _module.__default.LambdaMiddle(v_56: Seq, v_57: int): bool;
function _module.__default.LambdaMiddle#canCall(v_56: Seq, v_57: int): bool;
function _module.__default.LambdaMiddle#requires(v_56: Seq, v_57: int): bool;
axiom (forall v_56: Seq, v_57: int :: { _module.__default.LambdaMiddle#requires(v_56, v_57) } (_module.__default.LambdaMiddle#requires(v_56, v_57) == true));
axiom (forall v_56: Seq, v_57: int :: { _module.__default.LambdaMiddle#requires(v_56, v_57) } (_module.__default.LambdaMiddle#requires(v_56, v_57) ==> _module.__default.LambdaMiddle#canCall(v_56, v_57)));
function LambdaHandle_52(c_0: int): HandleType;
axiom (forall c_0: int, la_0: Box :: { Apply#1(LambdaHandle_52(c_0), la_0) } (Apply#1(LambdaHandle_52(c_0), la_0) == Box_Int(Mul(Unbox_Int(la_0), c_0))));
axiom (forall c_0: int, la_0: Box :: { Requires#1(LambdaHandle_52(c_0), la_0) } Requires#1(LambdaHandle_52(c_0), la_0));
axiom (forall c_0: int, la_0: Box :: { Reads#1(LambdaHandle_52(c_0), la_0) } (Reads#1(LambdaHandle_52(c_0), la_0) == Set#Empty()));
axiom (forall v_56: Seq, v_57: int :: { _module.__default.LambdaMiddle(v_56, v_57) } (_module.__default.LambdaMiddle#canCall(v_56, v_57) ==> (((v_57 < Unbox_Int(Seq#Index(v_56, LitInt(0)))) ==> (Requires#1(LambdaHandle_52(v_57), Box_Int(LitInt(3))) && ((LitInt(0) < Unbox_Int(Apply#1(LambdaHandle_52(v_57), Box_Int(LitInt(3))))) ==> ((v_57 < Unbox_Int(Seq#Index(v_56, LitInt(1)))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_56, LitInt(2)))))))) && (_module.__default.LambdaMiddle(v_56, v_57) == (((((v_57 < Unbox_Int(Seq#Index(v_56, LitInt(0)))) && (LitInt(0) < Unbox_Int(Apply#1(LambdaHandle_52(v_57), Box_Int(LitInt(3)))))) && (v_57 < Unbox_Int(Seq#Index(v_56, LitInt(1))))) && _module.__default.P(Unbox_Int(Seq#Index(v_56, LitInt(2))))) && (LitInt(0) < Div(Unbox_Int(Seq#Index(v_56, LitInt(3))), v_57)))))));
function _module.__default.LambdaLast(v_58: Seq, v_59: int): bool;
function _module.__default.LambdaLast#canCall(v_58: Seq, v_59: int): bool;
function _module.__default.LambdaLast#requires(v_58: Seq, v_59: int): bool;
axiom (forall v_58: Seq, v_59: int :: { _module.__default.LambdaLast#requires(v_58, v_59) } (_module.__default.LambdaLast#requires(v_58, v_59) == true));
axiom (forall v_58: Seq, v_59: int :: { _module.__default.LambdaLast#requires(v_58, v_59) } (_module.__default.LambdaLast#requires(v_58, v_59) ==> _module.__default.LambdaLast#canCall(v_58, v_59)));
function LambdaHandle_54(c_0: int): HandleType;
axiom (forall c_0: int, la_0: Box :: { Apply#1(LambdaHandle_54(c_0), la_0) } (Apply#1(LambdaHandle_54(c_0), la_0) == Box_Int((Unbox_Int(la_0) - c_0))));
axiom (forall c_0: int, la_0: Box :: { Requires#1(LambdaHandle_54(c_0), la_0) } Requires#1(LambdaHandle_54(c_0), la_0));
axiom (forall c_0: int, la_0: Box :: { Reads#1(LambdaHandle_54(c_0), la_0) } (Reads#1(LambdaHandle_54(c_0), la_0) == Set#Empty()));
axiom (forall v_58: Seq, v_59: int :: { _module.__default.LambdaLast(v_58, v_59) } (_module.__default.LambdaLast#canCall(v_58, v_59) ==> ((!((v_59 < Unbox_Int(Seq#Index(v_58, LitInt(0))))) ==> (_module.__default.P#canCall(Unbox_Int(Seq#Index(v_58, LitInt(2)))) && (!(_module.__default.P(Unbox_Int(Seq#Index(v_58, LitInt(2))))) ==> (!((LitInt(0) < Div(Unbox_Int(Seq#Index(v_58, LitInt(3))), v_59))) ==> Requires#1(LambdaHandle_54(v_59), Box_Int(LitInt(3))))))) && (_module.__default.LambdaLast(v_58, v_59) == ((((v_59 < Unbox_Int(Seq#Index(v_58, LitInt(0)))) || _module.__default.P(Unbox_Int(Seq#Index(v_58, LitInt(2))))) || (LitInt(0) < Div(Unbox_Int(Seq#Index(v_58, LitInt(3))), v_59))) || (LitInt(0) < Unbox_Int(Apply#1(LambdaHandle_54(v_59), Box_Int(LitInt(3))))))))));
function _module.__default.FunctionValue(v_60: HandleType, v_61: Seq, v_62: int): bool;
function _module.__default.FunctionValue#canCall(v_60: HandleType, v_61: Seq, v_62: int): bool;
function _module.__default.FunctionValue#requires(v_60: HandleType, v_61: Seq, v_62: int): bool;
axiom (forall v_60: HandleType, v_61: Seq, v_62: int :: { _module.__default.FunctionValue#requires(v_60, v_61, v_62) } (_module.__default.FunctionValue#requires(v_60, v_61, v_62) == true));
axiom (forall v_60: HandleType, v_61: Seq, v_62: int :: { _module.__default.FunctionValue#requires(v_60, v_61, v_62) } (_module.__default.FunctionValue#requires(v_60, v_61, v_62) ==> _module.__default.FunctionValue#canCall(v_60, v_61, v_62)));
const FnHandle_56: HandleType;
axiom (forall la_0: Box :: { Apply#1(FnHandle_56, la_0) } (Apply#1(FnHandle_56, la_0) == Box_Bool(_module.__default.Even(Unbox_Int(la_0)))));
axiom (forall lu_0: int :: { _module.__default.Even(lu_0) } (Apply#1(FnHandle_56, Box_Int(lu_0)) == Box_Bool(_module.__default.Even(lu_0))));
axiom (forall la_0: Box :: { Requires#1(FnHandle_56, la_0) } (Requires#1(FnHandle_56, la_0) == _module.__default.Even#requires(Unbox_Int(la_0))));
axiom (forall la_0: Box :: { Reads#1(FnHandle_56, la_0) } (Reads#1(FnHandle_56, la_0) == Set#Empty()));
axiom (forall v_60: HandleType, v_61: Seq, v_62: int :: { _module.__default.FunctionValue(v_60, v_61, v_62) } (_module.__default.FunctionValue#canCall(v_60, v_61, v_62) ==> (((v_62 < Unbox_Int(Seq#Index(v_61, LitInt(0)))) ==> ((v_60 == FnHandle_56) ==> (Requires#1(v_60, Box_Int(Unbox_Int(Seq#Index(v_61, LitInt(1))))) && (Unbox_Bool(Apply#1(v_60, Box_Int(Unbox_Int(Seq#Index(v_61, LitInt(1)))))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_61, LitInt(2)))))))) && (_module.__default.FunctionValue(v_60, v_61, v_62) == (((((v_62 < Unbox_Int(Seq#Index(v_61, LitInt(0)))) && (v_60 == FnHandle_56)) && Unbox_Bool(Apply#1(v_60, Box_Int(Unbox_Int(Seq#Index(v_61, LitInt(1))))))) && _module.__default.P(Unbox_Int(Seq#Index(v_61, LitInt(2))))) && (LitInt(0) < Div(Unbox_Int(Seq#Index(v_61, LitInt(3))), v_62)))))));
function _module.__default.StringFirst(v_63: Seq, v_64: Seq, v_65: int): bool;
function _module.__default.StringFirst#canCall(v_63: Seq, v_64: Seq, v_65: int): bool;
function _module.__default.StringFirst#requires(v_63: Seq, v_64: Seq, v_65: int): bool;
axiom (forall v_63: Seq, v_64: Seq, v_65: int :: { _module.__default.StringFirst#requires(v_63, v_64, v_65) } (_module.__default.StringFirst#requires(v_63, v_64, v_65) == true));
axiom (forall v_63: Seq, v_64: Seq, v_65: int :: { _module.__default.StringFirst#requires(v_63, v_64, v_65) } (_module.__default.StringFirst#requires(v_63, v_64, v_65) ==> _module.__default.StringFirst#canCall(v_63, v_64, v_65)));
function $StrLit#Id(s: Seq): int;
const $StrLit#0: Seq;
axiom (Seq#Length($StrLit#0) == 5);
axiom ($StrLit#Id($StrLit#0) == 0);
axiom (forall $i: int :: { Seq#Index($StrLit#0, $i) } (((0 <= $i) && ($i < 5)) ==> (Seq#Index($StrLit#0, $i) == (if ($i < 2) then (if ($i < 1) then Box_Char(char#FromInt(102)) else Box_Char(char#FromInt(105))) else (if ($i < 3) then Box_Char(char#FromInt(114)) else (if ($i < 4) then Box_Char(char#FromInt(115)) else Box_Char(char#FromInt(116))))))));
axiom (forall $x: Box :: { Seq#Contains($StrLit#0, $x) } (Seq#Contains($StrLit#0, $x) <==> ((((($x == Box_Char(char#FromInt(102))) || ($x == Box_Char(char#FromInt(105)))) || ($x == Box_Char(char#FromInt(114)))) || ($x == Box_Char(char#FromInt(115)))) || ($x == Box_Char(char#FromInt(116))))));
axiom (forall v_63: Seq, v_64: Seq, v_65: int :: { _module.__default.StringFirst(v_63, v_64, v_65) } (_module.__default.StringFirst#canCall(v_63, v_64, v_65) ==> ((Seq#Equal(v_63, LitSeq($StrLit#0)) ==> ((v_65 < Unbox_Int(Seq#Index(v_64, LitInt(1)))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_64, LitInt(2)))))) && (_module.__default.StringFirst(v_63, v_64, v_65) == (((Seq#Equal(v_63, LitSeq($StrLit#0)) && (v_65 < Unbox_Int(Seq#Index(v_64, LitInt(1))))) && _module.__default.P(Unbox_Int(Seq#Index(v_64, LitInt(2))))) && (LitInt(0) < Div(Unbox_Int(Seq#Index(v_64, LitInt(3))), v_65)))))));
function _module.__default.StringMiddle(v_66: Seq, v_67: Seq, v_68: int): bool;
function _module.__default.StringMiddle#canCall(v_66: Seq, v_67: Seq, v_68: int): bool;
function _module.__default.StringMiddle#requires(v_66: Seq, v_67: Seq, v_68: int): bool;
axiom (forall v_66: Seq, v_67: Seq, v_68: int :: { _module.__default.StringMiddle#requires(v_66, v_67, v_68) } (_module.__default.StringMiddle#requires(v_66, v_67, v_68) == true));
axiom (forall v_66: Seq, v_67: Seq, v_68: int :: { _module.__default.StringMiddle#requires(v_66, v_67, v_68) } (_module.__default.StringMiddle#requires(v_66, v_67, v_68) ==> _module.__default.StringMiddle#canCall(v_66, v_67, v_68)));
const $StrLit#1: Seq;
axiom (Seq#Length($StrLit#1) == 6);
axiom ($StrLit#Id($StrLit#1) == 1);
axiom (forall $i: int :: { Seq#Index($StrLit#1, $i) } (((0 <= $i) && ($i < 6)) ==> (Seq#Index($StrLit#1, $i) == (if ($i < 3) then (if ($i < 1) then Box_Char(char#FromInt(109)) else (if ($i < 2) then Box_Char(char#FromInt(105)) else Box_Char(char#FromInt(100)))) else (if ($i < 4) then Box_Char(char#FromInt(100)) else (if ($i < 5) then Box_Char(char#FromInt(108)) else Box_Char(char#FromInt(101))))))));
axiom (forall $x: Box :: { Seq#Contains($StrLit#1, $x) } (Seq#Contains($StrLit#1, $x) <==> ((((($x == Box_Char(char#FromInt(109))) || ($x == Box_Char(char#FromInt(105)))) || ($x == Box_Char(char#FromInt(100)))) || ($x == Box_Char(char#FromInt(108)))) || ($x == Box_Char(char#FromInt(101))))));
const $SeqLit#0: Seq;
axiom (Seq#Length($SeqLit#0) == 4);
axiom (forall $i: int :: { Seq#Index($SeqLit#0, $i) } (((0 <= $i) && ($i < 4)) ==> (Seq#Index($SeqLit#0, $i) == (if ($i < 2) then (if ($i < 1) then Box_Int(LitInt(1)) else Box_Int(LitInt(2))) else (if ($i < 3) then Box_Int(LitInt(3)) else Box_Int(LitInt(4)))))));
axiom (forall $x: Box :: { Seq#Contains($SeqLit#0, $x) } (Seq#Contains($SeqLit#0, $x) <==> (((($x == Box_Int(LitInt(1))) || ($x == Box_Int(LitInt(2)))) || ($x == Box_Int(LitInt(3)))) || ($x == Box_Int(LitInt(4))))));
axiom (MultiSet#FromSeq($SeqLit#0) == MultiSet#UnionOne(MultiSet#UnionOne(MultiSet#UnionOne(MultiSet#UnionOne(MultiSet#Empty(), Box_Int(LitInt(1))), Box_Int(LitInt(2))), Box_Int(LitInt(3))), Box_Int(LitInt(4))));
axiom (forall v_66: Seq, v_67: Seq, v_68: int :: { _module.__default.StringMiddle(v_66, v_67, v_68) } (_module.__default.StringMiddle#canCall(v_66, v_67, v_68) ==> (((v_68 < Unbox_Int(Seq#Index(v_67, LitInt(0)))) ==> (!(Seq#Equal(v_66, LitSeq($StrLit#1))) ==> ((v_68 < Unbox_Int(Seq#Index(v_67, LitInt(1)))) ==> (!(Seq#Equal(v_67, LitSeq($SeqLit#0))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_67, LitInt(2)))))))) && (_module.__default.StringMiddle(v_66, v_67, v_68) == ((((((v_68 < Unbox_Int(Seq#Index(v_67, LitInt(0)))) && !(Seq#Equal(v_66, LitSeq($StrLit#1)))) && (v_68 < Unbox_Int(Seq#Index(v_67, LitInt(1))))) && !(Seq#Equal(v_67, LitSeq($SeqLit#0)))) && _module.__default.P(Unbox_Int(Seq#Index(v_67, LitInt(2))))) && (LitInt(0) < Div(Unbox_Int(Seq#Index(v_67, LitInt(3))), v_68)))))));
function _module.__default.StringLast(v_69: Seq, v_70: Seq, v_71: int): bool;
function _module.__default.StringLast#canCall(v_69: Seq, v_70: Seq, v_71: int): bool;
function _module.__default.StringLast#requires(v_69: Seq, v_70: Seq, v_71: int): bool;
axiom (forall v_69: Seq, v_70: Seq, v_71: int :: { _module.__default.StringLast#requires(v_69, v_70, v_71) } (_module.__default.StringLast#requires(v_69, v_70, v_71) == true));
axiom (forall v_69: Seq, v_70: Seq, v_71: int :: { _module.__default.StringLast#requires(v_69, v_70, v_71) } (_module.__default.StringLast#requires(v_69, v_70, v_71) ==> _module.__default.StringLast#canCall(v_69, v_70, v_71)));
const $StrLit#2: Seq;
axiom (Seq#Length($StrLit#2) == 4);
axiom ($StrLit#Id($StrLit#2) == 2);
axiom (forall $i: int :: { Seq#Index($StrLit#2, $i) } (((0 <= $i) && ($i < 4)) ==> (Seq#Index($StrLit#2, $i) == (if ($i < 2) then (if ($i < 1) then Box_Char(char#FromInt(108)) else Box_Char(char#FromInt(97))) else (if ($i < 3) then Box_Char(char#FromInt(115)) else Box_Char(char#FromInt(116)))))));
axiom (forall $x: Box :: { Seq#Contains($StrLit#2, $x) } (Seq#Contains($StrLit#2, $x) <==> (((($x == Box_Char(char#FromInt(108))) || ($x == Box_Char(char#FromInt(97)))) || ($x == Box_Char(char#FromInt(115)))) || ($x == Box_Char(char#FromInt(116))))));
axiom (forall v_69: Seq, v_70: Seq, v_71: int :: { _module.__default.StringLast(v_69, v_70, v_71) } (_module.__default.StringLast#canCall(v_69, v_70, v_71) ==> (((v_71 < Unbox_Int(Seq#Index(v_70, LitInt(0)))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_70, LitInt(2))))) && (_module.__default.StringLast(v_69, v_70, v_71) == ((((v_71 < Unbox_Int(Seq#Index(v_70, LitInt(0)))) && _module.__default.P(Unbox_Int(Seq#Index(v_70, LitInt(2))))) && (LitInt(0) < Div(Unbox_Int(Seq#Index(v_70, LitInt(3))), v_71))) && Seq#Equal(v_69, LitSeq($StrLit#2)))))));
function _module.__default.StatementExpr(v_72: Seq, v_73: int): bool;
function _module.__default.StatementExpr#canCall(v_72: Seq, v_73: int): bool;
function _module.__default.StatementExpr#requires(v_72: Seq, v_73: int): bool;
axiom (forall v_72: Seq, v_73: int :: { _module.__default.StatementExpr#requires(v_72, v_73) } (_module.__default.StatementExpr#requires(v_72, v_73) == true));
axiom (forall v_72: Seq, v_73: int :: { _module.__default.StatementExpr#requires(v_72, v_73) } (_module.__default.StatementExpr#requires(v_72, v_73) ==> _module.__default.StatementExpr#canCall(v_72, v_73)));
axiom (forall v_72: Seq, v_73: int :: { _module.__default.StatementExpr(v_72, v_73) } (_module.__default.StatementExpr#canCall(v_72, v_73) ==> (((v_73 < Unbox_Int(Seq#Index(v_72, LitInt(0)))) ==> ((v_73 < Unbox_Int(Seq#Index(v_72, LitInt(1)))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_72, LitInt(2)))))) && (_module.__default.StatementExpr(v_72, v_73) == ((((v_73 < Unbox_Int(Seq#Index(v_72, LitInt(0)))) && (v_73 < Unbox_Int(Seq#Index(v_72, LitInt(1))))) && _module.__default.P(Unbox_Int(Seq#Index(v_72, LitInt(2))))) && (LitInt(0) < Div(Unbox_Int(Seq#Index(v_72, LitInt(3))), v_73)))))));
function _module.__default.Heap($Heap: Heap, v_74: ref, v_75: ref, v_76: Seq, v_77: int): bool;
function _module.__default.Heap#canCall($Heap: Heap, v_74: ref, v_75: ref, v_76: Seq, v_77: int): bool;
function _module.__default.Heap#requires($Heap: Heap, v_74: ref, v_75: ref, v_76: Seq, v_77: int): bool;
axiom (forall $Heap: Heap, v_74: ref, v_75: ref, v_76: Seq, v_77: int :: { _module.__default.Heap#requires($Heap, v_74, v_75, v_76, v_77) } (_module.__default.Heap#requires($Heap, v_74, v_75, v_76, v_77) == (((v_74 != null) && (dtype(v_74) == 1)) && ((v_75 != null) ==> (dtype(v_75) == 1)))));
axiom (forall $Heap: Heap, v_74: ref, v_75: ref, v_76: Seq, v_77: int :: { _module.__default.Heap#requires($Heap, v_74, v_75, v_76, v_77) } (_module.__default.Heap#requires($Heap, v_74, v_75, v_76, v_77) ==> _module.__default.Heap#canCall($Heap, v_74, v_75, v_76, v_77)));
axiom (forall $Heap: Heap, v_74: ref, v_75: ref, v_76: Seq, v_77: int :: { _module.__default.Heap($Heap, v_74, v_75, v_76, v_77) } (_module.__default.Heap#canCall($Heap, v_74, v_75, v_76, v_77) ==> ((!((v_75 == null)) ==> ((v_77 < Unbox_Int(read($Heap, v_75, _module.Cell.data))) ==> ((LitInt(0) < Div(Unbox_Int(read($Heap, v_74, _module.Cell.data)), Unbox_Int(read($Heap, v_75, _module.Cell.data)))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_76, LitInt(2))))))) && (_module.__default.Heap($Heap, v_74, v_75, v_76, v_77) == ((((!((v_75 == null)) && (v_77 < Unbox_Int(read($Heap, v_75, _module.Cell.data)))) && (LitInt(0) < Div(Unbox_Int(read($Heap, v_74, _module.Cell.data)), Unbox_Int(read($Heap, v_75, _module.Cell.data))))) && _module.__default.P(Unbox_Int(Seq#Index(v_76, LitInt(2))))) && (LitInt(0) < Div(Unbox_Int(Seq#Index(v_76, LitInt(3))), v_77)))))));
axiom (forall $h0: Heap, $h1: Heap, v_74: ref, v_75: ref, v_76: Seq, v_77: int :: { $IsHeapAnchor($h0), $HeapSucc($h0, $h1), _module.__default.Heap($h1, v_74, v_75, v_76, v_77) } ((((((((($IsGoodHeap($h0) && $IsGoodHeap($h1)) && $IsHeapAnchor($h0)) && $HeapSucc($h0, $h1)) && ((v_74 != null) && (dtype(v_74) == 1))) && ((v_74 == null) || Unbox_Bool(read($h0, v_74, alloc)))) && ((v_75 != null) ==> (dtype(v_75) == 1))) && ((v_75 == null) || Unbox_Bool(read($h0, v_75, alloc)))) && (forall $o: ref :: { $h0[$o] } { $h1[$o] } (((($o != null) && Unbox_Bool(read($h0, $o, alloc))) && (($o == v_74) || ($o == v_75))) ==> ($h0[$o] == $h1[$o])))) ==> ((_module.__default.Heap($h0, v_74, v_75, v_76, v_77) == _module.__default.Heap($h1, v_74, v_75, v_76, v_77)) && (_module.__default.Heap#canCall($h0, v_74, v_75, v_76, v_77) == _module.__default.Heap#canCall($h1, v_74, v_75, v_76, v_77)))));
function _module.__default.TwoState($Heap_old: Heap, $Heap: Heap, v_78: ref, v_79: Seq, v_80: int): bool;
function _module.__default.TwoState#canCall($Heap_old: Heap, $Heap: Heap, v_78: ref, v_79: Seq, v_80: int): bool;
function _module.__default.TwoState#requires($Heap_old: Heap, $Heap: Heap, v_78: ref, v_79: Seq, v_80: int): bool;
axiom (forall $Heap_old: Heap, $Heap: Heap, v_78: ref, v_79: Seq, v_80: int :: { _module.__default.TwoState#requires($Heap_old, $Heap, v_78, v_79, v_80) } (_module.__default.TwoState#requires($Heap_old, $Heap, v_78, v_79, v_80) == ((v_78 != null) && (dtype(v_78) == 1))));
axiom (forall $Heap_old: Heap, $Heap: Heap, v_78: ref, v_79: Seq, v_80: int :: { _module.__default.TwoState#requires($Heap_old, $Heap, v_78, v_79, v_80) } (_module.__default.TwoState#requires($Heap_old, $Heap, v_78, v_79, v_80) ==> _module.__default.TwoState#canCall($Heap_old, $Heap, v_78, v_79, v_80)));
axiom (forall $Heap_old: Heap, $Heap: Heap, v_78: ref, v_79: Seq, v_80: int :: { _module.__default.TwoState($Heap_old, $Heap, v_78, v_79, v_80) } (_module.__default.TwoState#canCall($Heap_old, $Heap, v_78, v_79, v_80) ==> (((v_80 < Unbox_Int(read($Heap_old, v_78, _module.Cell.data))) ==> ((LitInt(0) < Div(Unbox_Int(read($Heap, v_78, _module.Cell.data)), Unbox_Int(read($Heap_old, v_78, _module.Cell.data)))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_79, LitInt(2)))))) && (_module.__default.TwoState($Heap_old, $Heap, v_78, v_79, v_80) == ((((v_80 < Unbox_Int(read($Heap_old, v_78, _module.Cell.data))) && (LitInt(0) < Div(Unbox_Int(read($Heap, v_78, _module.Cell.data)), Unbox_Int(read($Heap_old, v_78, _module.Cell.data))))) && _module.__default.P(Unbox_Int(Seq#Index(v_79, LitInt(2))))) && (LitInt(0) < Div(Unbox_Int(Seq#Index(v_79, LitInt(3))), v_80)))))));
function _module.__default.BitVectors(v_81: bv8, v_82: bv8, v_83: int, v_84: Seq): bool;
function _module.__default.BitVectors#canCall(v_81: bv8, v_82: bv8, v_83: int, v_84: Seq): bool;
function _module.__default.BitVectors#requires(v_81: bv8, v_82: bv8, v_83: int, v_84: Seq): bool;
axiom (forall v_81: bv8, v_82: bv8, v_83: int, v_84: Seq :: { _module.__default.BitVectors#requires(v_81, v_82, v_83, v_84) } (_module.__default.BitVectors#requires(v_81, v_82, v_83, v_84) == (v_83 == 0)));
axiom (forall v_81: bv8, v_82: bv8, v_83: int, v_84: Seq :: { _module.__default.BitVectors#requires(v_81, v_82, v_83, v_84) } (_module.__default.BitVectors#requires(v_81, v_82, v_83, v_84) ==> _module.__default.BitVectors#canCall(v_81, v_82, v_83, v_84)));
axiom (forall v_81: bv8, v_82: bv8, v_83: int, v_84: Seq :: { _module.__default.BitVectors(v_81, v_82, v_83, v_84) } (_module.__default.BitVectors#canCall(v_81, v_82, v_83, v_84) ==> ((bvugt(bvudiv(v_81, v_82), 1bv8) ==> ((bvand(v_81, v_82) == 0bv8) ==> (!((bvshl(v_81, 1bv8) == v_82)) ==> (bvuge(bvor(bvshl(v_81, 2bv8), bvlshr(v_81, bvsub(8bv8, 2bv8))), v_82) ==> ((v_83 == v_83) ==> ((LitInt(0) <= v_83) ==> ((LitInt(0) < Unbox_Int(Seq#Index(v_84, LitInt(0)))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_84, LitInt(1))))))))))) && (_module.__default.BitVectors(v_81, v_82, v_83, v_84) == (((((((bvugt(bvudiv(v_81, v_82), 1bv8) && (bvand(v_81, v_82) == 0bv8)) && !((bvshl(v_81, 1bv8) == v_82))) && bvuge(bvor(bvshl(v_81, 2bv8), bvlshr(v_81, bvsub(8bv8, 2bv8))), v_82)) && (v_83 == v_83)) && (LitInt(0) <= v_83)) && (LitInt(0) < Unbox_Int(Seq#Index(v_84, LitInt(0))))) && _module.__default.P(Unbox_Int(Seq#Index(v_84, LitInt(1)))))))));
function _module.__default.Relations(v_85: DatatypeType, v_86: DatatypeType, v_87: [Box]bool, v_88: [Box]bool, v_89: Map, v_90: real, v_91: Seq): bool;
function _module.__default.Relations#canCall(v_85: DatatypeType, v_86: DatatypeType, v_87: [Box]bool, v_88: [Box]bool, v_89: Map, v_90: real, v_91: Seq): bool;
function _module.__default.Relations#requires(v_85: DatatypeType, v_86: DatatypeType, v_87: [Box]bool, v_88: [Box]bool, v_89: Map, v_90: real, v_91: Seq): bool;
axiom (forall v_85: DatatypeType, v_86: DatatypeType, v_87: [Box]bool, v_88: [Box]bool, v_89: Map, v_90: real, v_91: Seq :: { _module.__default.Relations#requires(v_85, v_86, v_87, v_88, v_89, v_90, v_91) } (_module.__default.Relations#requires(v_85, v_86, v_87, v_88, v_89, v_90, v_91) == ($Is__module.Color(v_85) && $Is__module.Color(v_86))));
axiom (forall v_85: DatatypeType, v_86: DatatypeType, v_87: [Box]bool, v_88: [Box]bool, v_89: Map, v_90: real, v_91: Seq :: { _module.__default.Relations#requires(v_85, v_86, v_87, v_88, v_89, v_90, v_91) } (_module.__default.Relations#requires(v_85, v_86, v_87, v_88, v_89, v_90, v_91) ==> _module.__default.Relations#canCall(v_85, v_86, v_87, v_88, v_89, v_90, v_91)));
axiom (forall v_85: DatatypeType, v_86: DatatypeType, v_87: [Box]bool, v_88: [Box]bool, v_89: Map, v_90: real, v_91: Seq :: { _module.__default.Relations(v_85, v_86, v_87, v_88, v_89, v_90, v_91) } (_module.__default.Relations#canCall(v_85, v_86, v_87, v_88, v_89, v_90, v_91) ==> (_module.__default.Relations(v_85, v_86, v_87, v_88, v_89, v_90, v_91) == ((((((((((((((!((v_85 == v_86)) && is#_module.Color.Blue(v_85)) && (LitInt(0) < _module.Color.v(v_85))) && Set#Subset(v_87, v_88)) && Set#Disjoint(v_87, v_88)) && v_87[Box_Int(LitInt(3))]) && !(Map#Domain(v_89)[Box_Int(LitInt(4))])) && (Set#Subset(v_87, Set#Union(v_87, v_88)) && !(Set#Equal(v_87, Set#Union(v_87, v_88))))) && (LitInt(0) < Unbox_Int(Map#Elements(v_89)[Box_Int(LitInt(3))]))) && (1.0 <= (v_90 / v_90))) && ((Seq#Length(v_91) <= Seq#Length(Seq#Append(v_91, v_91))) && Seq#SameUntil(v_91, Seq#Append(v_91, v_91), Seq#Length(v_91)))) && (char#ToInt(LitChar(char#FromInt(97))) < char#ToInt(LitChar(char#FromInt(98))))) && ((v_85 == v_86) <==> Set#Equal(v_87, v_88))) && (Seq#Rank(Seq#Drop(v_91, LitInt(1))) < Seq#Rank(v_91))) && (LitInt(0) < Unbox_Int(Seq#Index(v_91, LitInt(0))))))));
function Comp_69(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_69(cc_0)[cx] } (Comp_69(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
function Comp_70(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_70(cc_0)[cx] } (Comp_70(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
function Box_Bv8(x: bv8): Box;
function Unbox_Bv8(b: Box): bv8;
axiom (forall x: bv8 :: { Box_Bv8(x) } (Unbox_Bv8(Box_Bv8(x)) == x));

procedure {:verboseName "Even (well-formedness)"} CheckWellformed$$_module.__default.Even(v_3: int)
{
  var res_3: bool;
  assert {:msg "possible division by zero"} (LitInt(2) != 0);
  res_3 := ((v_3 mod 2) == LitInt(0));
  assume (_module.__default.Even(v_3) == res_3);
}

procedure {:verboseName "PlainAnd (well-formedness)"} CheckWellformed$$_module.__default.PlainAnd(v_4: Seq, v_5: int, v_6: int)
{
  var res_4: bool;
  assert {:msg "index out of range"} ((LitInt(3) < Seq#Length(v_4)) ==> ((0 <= LitInt(0)) && (LitInt(0) < Seq#Length(v_4))));
  assert {:msg "index out of range"} (((LitInt(3) < Seq#Length(v_4)) && (v_5 < Unbox_Int(Seq#Index(v_4, LitInt(0))))) ==> ((0 <= LitInt(1)) && (LitInt(1) < Seq#Length(v_4))));
  assert {:msg "possible division by zero"} (((LitInt(3) < Seq#Length(v_4)) && (v_5 < Unbox_Int(Seq#Index(v_4, LitInt(0))))) ==> (v_5 != 0));
  assert {:msg "index out of range"} ((((LitInt(3) < Seq#Length(v_4)) && (v_5 < Unbox_Int(Seq#Index(v_4, LitInt(0))))) && (v_6 < Div(Unbox_Int(Seq#Index(v_4, LitInt(1))), v_5))) ==> ((0 <= LitInt(2)) && (LitInt(2) < Seq#Length(v_4))));
  assert {:msg "function precondition could not be proved"} ((((LitInt(3) < Seq#Length(v_4)) && (v_5 < Unbox_Int(Seq#Index(v_4, LitInt(0))))) && (v_6 < Div(Unbox_Int(Seq#Index(v_4, LitInt(1))), v_5))) ==> _module.__default.P#pre(Unbox_Int(Seq#Index(v_4, LitInt(2)))));
  assume ((LitInt(3) < Seq#Length(v_4)) ==> ((v_5 < Unbox_Int(Seq#Index(v_4, LitInt(0)))) ==> ((v_6 < Div(Unbox_Int(Seq#Index(v_4, LitInt(1))), v_5)) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_4, LitInt(2)))))));
  assert {:msg "index out of range"} (((((LitInt(3) < Seq#Length(v_4)) && (v_5 < Unbox_Int(Seq#Index(v_4, LitInt(0))))) && (v_6 < Div(Unbox_Int(Seq#Index(v_4, LitInt(1))), v_5))) && _module.__default.P(Unbox_Int(Seq#Index(v_4, LitInt(2))))) ==> ((0 <= LitInt(3)) && (LitInt(3) < Seq#Length(v_4))));
  assume ((LitInt(3) < Seq#Length(v_4)) ==> ((v_5 < Unbox_Int(Seq#Index(v_4, LitInt(0)))) ==> ((v_6 < Div(Unbox_Int(Seq#Index(v_4, LitInt(1))), v_5)) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_4, LitInt(2)))))));
  assert {:msg "possible division by zero"} (((((LitInt(3) < Seq#Length(v_4)) && (v_5 < Unbox_Int(Seq#Index(v_4, LitInt(0))))) && (v_6 < Div(Unbox_Int(Seq#Index(v_4, LitInt(1))), v_5))) && _module.__default.P(Unbox_Int(Seq#Index(v_4, LitInt(2))))) ==> (v_6 != 0));
  assume ((LitInt(3) < Seq#Length(v_4)) ==> ((v_5 < Unbox_Int(Seq#Index(v_4, LitInt(0)))) ==> ((v_6 < Div(Unbox_Int(Seq#Index(v_4, LitInt(1))), v_5)) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_4, LitInt(2)))))));
  res_4 := (((((LitInt(3) < Seq#Length(v_4)) && (v_5 < Unbox_Int(Seq#Index(v_4, LitInt(0))))) && (v_6 < Div(Unbox_Int(Seq#Index(v_4, LitInt(1))), v_5))) && _module.__default.P(Unbox_Int(Seq#Index(v_4, LitInt(2))))) && (Mod(Unbox_Int(Seq#Index(v_4, LitInt(3))), v_6) == LitInt(0)));
  assume (_module.__default.PlainAnd(v_4, v_5, v_6) == res_4);
}

procedure {:verboseName "PlainOr (well-formedness)"} CheckWellformed$$_module.__default.PlainOr(v_7: Seq, v_8: int, v_9: int)
{
  var res_5: bool;
  assert {:msg "index out of range"} (!((Seq#Length(v_7) <= LitInt(3))) ==> ((0 <= LitInt(0)) && (LitInt(0) < Seq#Length(v_7))));
  assert {:msg "index out of range"} (!(((Seq#Length(v_7) <= LitInt(3)) || (v_8 < Unbox_Int(Seq#Index(v_7, LitInt(0)))))) ==> ((0 <= LitInt(1)) && (LitInt(1) < Seq#Length(v_7))));
  assert {:msg "possible division by zero"} (!(((Seq#Length(v_7) <= LitInt(3)) || (v_8 < Unbox_Int(Seq#Index(v_7, LitInt(0)))))) ==> (v_8 != 0));
  assert {:msg "index out of range"} (!((((Seq#Length(v_7) <= LitInt(3)) || (v_8 < Unbox_Int(Seq#Index(v_7, LitInt(0))))) || (v_9 < Div(Unbox_Int(Seq#Index(v_7, LitInt(1))), v_8)))) ==> ((0 <= LitInt(2)) && (LitInt(2) < Seq#Length(v_7))));
  assert {:msg "function precondition could not be proved"} (!((((Seq#Length(v_7) <= LitInt(3)) || (v_8 < Unbox_Int(Seq#Index(v_7, LitInt(0))))) || (v_9 < Div(Unbox_Int(Seq#Index(v_7, LitInt(1))), v_8)))) ==> _module.__default.P#pre(Unbox_Int(Seq#Index(v_7, LitInt(2)))));
  assume (!((Seq#Length(v_7) <= LitInt(3))) ==> (!((v_8 < Unbox_Int(Seq#Index(v_7, LitInt(0))))) ==> (!((v_9 < Div(Unbox_Int(Seq#Index(v_7, LitInt(1))), v_8))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_7, LitInt(2)))))));
  assert {:msg "index out of range"} (!(((((Seq#Length(v_7) <= LitInt(3)) || (v_8 < Unbox_Int(Seq#Index(v_7, LitInt(0))))) || (v_9 < Div(Unbox_Int(Seq#Index(v_7, LitInt(1))), v_8))) || _module.__default.P(Unbox_Int(Seq#Index(v_7, LitInt(2)))))) ==> ((0 <= LitInt(3)) && (LitInt(3) < Seq#Length(v_7))));
  assume (!((Seq#Length(v_7) <= LitInt(3))) ==> (!((v_8 < Unbox_Int(Seq#Index(v_7, LitInt(0))))) ==> (!((v_9 < Div(Unbox_Int(Seq#Index(v_7, LitInt(1))), v_8))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_7, LitInt(2)))))));
  assert {:msg "possible division by zero"} (!(((((Seq#Length(v_7) <= LitInt(3)) || (v_8 < Unbox_Int(Seq#Index(v_7, LitInt(0))))) || (v_9 < Div(Unbox_Int(Seq#Index(v_7, LitInt(1))), v_8))) || _module.__default.P(Unbox_Int(Seq#Index(v_7, LitInt(2)))))) ==> (v_9 != 0));
  assume (!((Seq#Length(v_7) <= LitInt(3))) ==> (!((v_8 < Unbox_Int(Seq#Index(v_7, LitInt(0))))) ==> (!((v_9 < Div(Unbox_Int(Seq#Index(v_7, LitInt(1))), v_8))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_7, LitInt(2)))))));
  res_5 := (((((Seq#Length(v_7) <= LitInt(3)) || (v_8 < Unbox_Int(Seq#Index(v_7, LitInt(0))))) || (v_9 < Div(Unbox_Int(Seq#Index(v_7, LitInt(1))), v_8))) || _module.__default.P(Unbox_Int(Seq#Index(v_7, LitInt(2))))) || (Mod(Unbox_Int(Seq#Index(v_7, LitInt(3))), v_9) == LitInt(0)));
  assume (_module.__default.PlainOr(v_7, v_8, v_9) == res_5);
}

procedure {:verboseName "ImpliesRight (well-formedness)"} CheckWellformed$$_module.__default.ImpliesRight(v_10: Seq, v_11: int, v_12: int)
{
  var res_6: bool;
  assert {:msg "index out of range"} ((LitInt(3) < Seq#Length(v_10)) ==> ((0 <= LitInt(0)) && (LitInt(0) < Seq#Length(v_10))));
  assert {:msg "index out of range"} ((LitInt(3) < Seq#Length(v_10)) ==> ((v_11 < Unbox_Int(Seq#Index(v_10, LitInt(0)))) ==> ((0 <= LitInt(1)) && (LitInt(1) < Seq#Length(v_10)))));
  assert {:msg "possible division by zero"} ((LitInt(3) < Seq#Length(v_10)) ==> ((v_11 < Unbox_Int(Seq#Index(v_10, LitInt(0)))) ==> (v_11 != 0)));
  assert {:msg "index out of range"} ((LitInt(3) < Seq#Length(v_10)) ==> ((v_11 < Unbox_Int(Seq#Index(v_10, LitInt(0)))) ==> ((v_12 < Div(Unbox_Int(Seq#Index(v_10, LitInt(1))), v_11)) ==> ((0 <= LitInt(2)) && (LitInt(2) < Seq#Length(v_10))))));
  assert {:msg "function precondition could not be proved"} ((LitInt(3) < Seq#Length(v_10)) ==> ((v_11 < Unbox_Int(Seq#Index(v_10, LitInt(0)))) ==> ((v_12 < Div(Unbox_Int(Seq#Index(v_10, LitInt(1))), v_11)) ==> _module.__default.P#pre(Unbox_Int(Seq#Index(v_10, LitInt(2)))))));
  assume ((LitInt(3) < Seq#Length(v_10)) ==> ((v_11 < Unbox_Int(Seq#Index(v_10, LitInt(0)))) ==> ((v_12 < Div(Unbox_Int(Seq#Index(v_10, LitInt(1))), v_11)) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_10, LitInt(2)))))));
  res_6 := ((LitInt(3) < Seq#Length(v_10)) ==> ((v_11 < Unbox_Int(Seq#Index(v_10, LitInt(0)))) ==> ((v_12 < Div(Unbox_Int(Seq#Index(v_10, LitInt(1))), v_11)) ==> _module.__default.P(Unbox_Int(Seq#Index(v_10, LitInt(2)))))));
  assume (_module.__default.ImpliesRight(v_10, v_11, v_12) == res_6);
}

procedure {:verboseName "ImpliesLeft (well-formedness)"} CheckWellformed$$_module.__default.ImpliesLeft(v_13: Seq, v_14: int, v_15: int)
{
  var res_7: bool;
  assert {:msg "index out of range"} ((LitInt(3) < Seq#Length(v_13)) ==> ((0 <= LitInt(0)) && (LitInt(0) < Seq#Length(v_13))));
  assert {:msg "index out of range"} (((LitInt(3) < Seq#Length(v_13)) ==> (v_14 < Unbox_Int(Seq#Index(v_13, LitInt(0))))) ==> ((0 <= LitInt(1)) && (LitInt(1) < Seq#Length(v_13))));
  assert {:msg "possible division by zero"} (((LitInt(3) < Seq#Length(v_13)) ==> (v_14 < Unbox_Int(Seq#Index(v_13, LitInt(0))))) ==> (v_14 != 0));
  assert {:msg "index out of range"} ((((LitInt(3) < Seq#Length(v_13)) ==> (v_14 < Unbox_Int(Seq#Index(v_13, LitInt(0))))) ==> (v_15 < Div(Unbox_Int(Seq#Index(v_13, LitInt(1))), v_14))) ==> ((0 <= LitInt(2)) && (LitInt(2) < Seq#Length(v_13))));
  assert {:msg "function precondition could not be proved"} ((((LitInt(3) < Seq#Length(v_13)) ==> (v_14 < Unbox_Int(Seq#Index(v_13, LitInt(0))))) ==> (v_15 < Div(Unbox_Int(Seq#Index(v_13, LitInt(1))), v_14))) ==> _module.__default.P#pre(Unbox_Int(Seq#Index(v_13, LitInt(2)))));
  assume ((((LitInt(3) < Seq#Length(v_13)) ==> (v_14 < Unbox_Int(Seq#Index(v_13, LitInt(0))))) ==> (v_15 < Div(Unbox_Int(Seq#Index(v_13, LitInt(1))), v_14))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_13, LitInt(2)))));
  res_7 := ((((LitInt(3) < Seq#Length(v_13)) ==> (v_14 < Unbox_Int(Seq#Index(v_13, LitInt(0))))) ==> (v_15 < Div(Unbox_Int(Seq#Index(v_13, LitInt(1))), v_14))) ==> _module.__default.P(Unbox_Int(Seq#Index(v_13, LitInt(2)))));
  assume (_module.__default.ImpliesLeft(v_13, v_14, v_15) == res_7);
}

procedure {:verboseName "ExpliesChain (well-formedness)"} CheckWellformed$$_module.__default.ExpliesChain(v_16: Seq, v_17: int, v_18: int)
{
  var res_8: bool;
  assert {:msg "index out of range"} ((LitInt(3) < Seq#Length(v_16)) ==> ((0 <= LitInt(0)) && (LitInt(0) < Seq#Length(v_16))));
  assert {:msg "index out of range"} ((LitInt(3) < Seq#Length(v_16)) ==> ((v_17 < Unbox_Int(Seq#Index(v_16, LitInt(0)))) ==> ((0 <= LitInt(1)) && (LitInt(1) < Seq#Length(v_16)))));
  assert {:msg "possible division by zero"} ((LitInt(3) < Seq#Length(v_16)) ==> ((v_17 < Unbox_Int(Seq#Index(v_16, LitInt(0)))) ==> (v_17 != 0)));
  assert {:msg "index out of range"} ((LitInt(3) < Seq#Length(v_16)) ==> ((v_17 < Unbox_Int(Seq#Index(v_16, LitInt(0)))) ==> ((v_18 < Div(Unbox_Int(Seq#Index(v_16, LitInt(1))), v_17)) ==> ((0 <= LitInt(2)) && (LitInt(2) < Seq#Length(v_16))))));
  assert {:msg "function precondition could not be proved"} ((LitInt(3) < Seq#Length(v_16)) ==> ((v_17 < Unbox_Int(Seq#Index(v_16, LitInt(0)))) ==> ((v_18 < Div(Unbox_Int(Seq#Index(v_16, LitInt(1))), v_17)) ==> _module.__default.P#pre(Unbox_Int(Seq#Index(v_16, LitInt(2)))))));
  assume ((LitInt(3) < Seq#Length(v_16)) ==> ((v_17 < Unbox_Int(Seq#Index(v_16, LitInt(0)))) ==> ((v_18 < Div(Unbox_Int(Seq#Index(v_16, LitInt(1))), v_17)) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_16, LitInt(2)))))));
  res_8 := ((LitInt(3) < Seq#Length(v_16)) ==> ((v_17 < Unbox_Int(Seq#Index(v_16, LitInt(0)))) ==> ((v_18 < Div(Unbox_Int(Seq#Index(v_16, LitInt(1))), v_17)) ==> _module.__default.P(Unbox_Int(Seq#Index(v_16, LitInt(2)))))));
  assume (_module.__default.ExpliesChain(v_16, v_17, v_18) == res_8);
}

procedure {:verboseName "ExpliesNested (well-formedness)"} CheckWellformed$$_module.__default.ExpliesNested(v_19: Seq, v_20: int, v_21: int)
{
  var res_9: bool;
  assert {:msg "index out of range"} ((0 <= LitInt(0)) && (LitInt(0) < Seq#Length(v_19)));
  assert {:msg "index out of range"} ((((v_20 < Unbox_Int(Seq#Index(v_19, LitInt(0)))) && (LitInt(3) < Seq#Length(v_19))) && (LitInt(0) < v_20)) ==> ((0 <= LitInt(1)) && (LitInt(1) < Seq#Length(v_19))));
  assert {:msg "possible division by zero"} ((((v_20 < Unbox_Int(Seq#Index(v_19, LitInt(0)))) && (LitInt(3) < Seq#Length(v_19))) && (LitInt(0) < v_20)) ==> (v_20 != 0));
  assert {:msg "index out of range"} (((((v_20 < Unbox_Int(Seq#Index(v_19, LitInt(0)))) && (LitInt(3) < Seq#Length(v_19))) && (LitInt(0) < v_20)) ==> (v_21 < Div(Unbox_Int(Seq#Index(v_19, LitInt(1))), v_20))) ==> ((0 <= LitInt(2)) && (LitInt(2) < Seq#Length(v_19))));
  assert {:msg "function precondition could not be proved"} (((((v_20 < Unbox_Int(Seq#Index(v_19, LitInt(0)))) && (LitInt(3) < Seq#Length(v_19))) && (LitInt(0) < v_20)) ==> (v_21 < Div(Unbox_Int(Seq#Index(v_19, LitInt(1))), v_20))) ==> _module.__default.P#pre(Unbox_Int(Seq#Index(v_19, LitInt(2)))));
  assume (((((v_20 < Unbox_Int(Seq#Index(v_19, LitInt(0)))) && (LitInt(3) < Seq#Length(v_19))) && (LitInt(0) < v_20)) ==> (v_21 < Div(Unbox_Int(Seq#Index(v_19, LitInt(1))), v_20))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_19, LitInt(2)))));
  res_9 := (((((v_20 < Unbox_Int(Seq#Index(v_19, LitInt(0)))) && (LitInt(3) < Seq#Length(v_19))) && (LitInt(0) < v_20)) ==> (v_21 < Div(Unbox_Int(Seq#Index(v_19, LitInt(1))), v_20))) ==> _module.__default.P(Unbox_Int(Seq#Index(v_19, LitInt(2)))));
  assume (_module.__default.ExpliesNested(v_19, v_20, v_21) == res_9);
}

procedure {:verboseName "Mixed (well-formedness)"} CheckWellformed$$_module.__default.Mixed(v_22: Seq, v_23: int, v_24: int)
{
  var res_10: bool;
  assert {:msg "index out of range"} ((LitInt(3) < Seq#Length(v_22)) ==> ((0 <= LitInt(0)) && (LitInt(0) < Seq#Length(v_22))));
  assert {:msg "index out of range"} (!(((LitInt(3) < Seq#Length(v_22)) && (v_23 < Unbox_Int(Seq#Index(v_22, LitInt(0)))))) ==> ((0 <= LitInt(1)) && (LitInt(1) < Seq#Length(v_22))));
  assert {:msg "possible division by zero"} (!(((LitInt(3) < Seq#Length(v_22)) && (v_23 < Unbox_Int(Seq#Index(v_22, LitInt(0)))))) ==> (v_23 != 0));
  assert {:msg "index out of range"} ((((LitInt(3) < Seq#Length(v_22)) && (v_23 < Unbox_Int(Seq#Index(v_22, LitInt(0))))) || (v_24 < Div(Unbox_Int(Seq#Index(v_22, LitInt(1))), v_23))) ==> ((0 <= LitInt(2)) && (LitInt(2) < Seq#Length(v_22))));
  assert {:msg "function precondition could not be proved"} ((((LitInt(3) < Seq#Length(v_22)) && (v_23 < Unbox_Int(Seq#Index(v_22, LitInt(0))))) || (v_24 < Div(Unbox_Int(Seq#Index(v_22, LitInt(1))), v_23))) ==> _module.__default.P#pre(Unbox_Int(Seq#Index(v_22, LitInt(2)))));
  assume ((((LitInt(3) < Seq#Length(v_22)) && (v_23 < Unbox_Int(Seq#Index(v_22, LitInt(0))))) || (v_24 < Div(Unbox_Int(Seq#Index(v_22, LitInt(1))), v_23))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_22, LitInt(2)))));
  assert {:msg "index out of range"} ((((LitInt(3) < Seq#Length(v_22)) && (v_23 < Unbox_Int(Seq#Index(v_22, LitInt(0))))) || (v_24 < Div(Unbox_Int(Seq#Index(v_22, LitInt(1))), v_23))) ==> (!(_module.__default.P(Unbox_Int(Seq#Index(v_22, LitInt(2))))) ==> ((0 <= LitInt(3)) && (LitInt(3) < Seq#Length(v_22)))));
  assume ((((LitInt(3) < Seq#Length(v_22)) && (v_23 < Unbox_Int(Seq#Index(v_22, LitInt(0))))) || (v_24 < Div(Unbox_Int(Seq#Index(v_22, LitInt(1))), v_23))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_22, LitInt(2)))));
  assert {:msg "index out of range"} (((((LitInt(3) < Seq#Length(v_22)) && (v_23 < Unbox_Int(Seq#Index(v_22, LitInt(0))))) || (v_24 < Div(Unbox_Int(Seq#Index(v_22, LitInt(1))), v_23))) && (_module.__default.P(Unbox_Int(Seq#Index(v_22, LitInt(2)))) || (LitInt(0) < Unbox_Int(Seq#Index(v_22, LitInt(3)))))) ==> ((0 <= LitInt(1)) && (LitInt(1) < Seq#Length(v_22))));
  assume ((((LitInt(3) < Seq#Length(v_22)) && (v_23 < Unbox_Int(Seq#Index(v_22, LitInt(0))))) || (v_24 < Div(Unbox_Int(Seq#Index(v_22, LitInt(1))), v_23))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_22, LitInt(2)))));
  assert {:msg "possible division by zero"} (((((LitInt(3) < Seq#Length(v_22)) && (v_23 < Unbox_Int(Seq#Index(v_22, LitInt(0))))) || (v_24 < Div(Unbox_Int(Seq#Index(v_22, LitInt(1))), v_23))) && (_module.__default.P(Unbox_Int(Seq#Index(v_22, LitInt(2)))) || (LitInt(0) < Unbox_Int(Seq#Index(v_22, LitInt(3)))))) ==> (v_24 != 0));
  assume ((((LitInt(3) < Seq#Length(v_22)) && (v_23 < Unbox_Int(Seq#Index(v_22, LitInt(0))))) || (v_24 < Div(Unbox_Int(Seq#Index(v_22, LitInt(1))), v_23))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_22, LitInt(2)))));
  res_10 := (((((LitInt(3) < Seq#Length(v_22)) && (v_23 < Unbox_Int(Seq#Index(v_22, LitInt(0))))) || (v_24 < Div(Unbox_Int(Seq#Index(v_22, LitInt(1))), v_23))) && (_module.__default.P(Unbox_Int(Seq#Index(v_22, LitInt(2)))) || (LitInt(0) < Unbox_Int(Seq#Index(v_22, LitInt(3)))))) ==> (Mod(Unbox_Int(Seq#Index(v_22, LitInt(1))), v_24) == LitInt(0)));
  assume (_module.__default.Mixed(v_22, v_23, v_24) == res_10);
}

procedure {:verboseName "Literals (well-formedness)"} CheckWellformed$$_module.__default.Literals(v_25: Seq, v_26: int)
{
  var res_11: bool;
  assert {:msg "index out of range"} ((0 <= LitInt(0)) && (LitInt(0) < Seq#Length(v_25)));
  assert {:msg "index out of range"} ((v_26 < Unbox_Int(Seq#Index(v_25, LitInt(0)))) ==> ((0 <= LitInt(1)) && (LitInt(1) < Seq#Length(v_25))));
  assert {:msg "index out of range"} (!(((v_26 < Unbox_Int(Seq#Index(v_25, LitInt(0)))) && (v_26 < Unbox_Int(Seq#Index(v_25, LitInt(1)))))) ==> ((0 <= LitInt(2)) && (LitInt(2) < Seq#Length(v_25))));
  assert {:msg "possible division by zero"} (!(((v_26 < Unbox_Int(Seq#Index(v_25, LitInt(0)))) && (v_26 < Unbox_Int(Seq#Index(v_25, LitInt(1)))))) ==> (v_26 != 0));
  assert {:msg "index out of range"} (!((((v_26 < Unbox_Int(Seq#Index(v_25, LitInt(0)))) && (v_26 < Unbox_Int(Seq#Index(v_25, LitInt(1))))) || (LitInt(0) < Div(Unbox_Int(Seq#Index(v_25, LitInt(2))), v_26)))) ==> (!(false) ==> ((0 <= LitInt(3)) && (LitInt(3) < Seq#Length(v_25)))));
  assert {:msg "index out of range"} (!(((((v_26 < Unbox_Int(Seq#Index(v_25, LitInt(0)))) && (v_26 < Unbox_Int(Seq#Index(v_25, LitInt(1))))) || (LitInt(0) < Div(Unbox_Int(Seq#Index(v_25, LitInt(2))), v_26))) || (LitInt(0) < Unbox_Int(Seq#Index(v_25, LitInt(3)))))) ==> ((0 <= LitInt(4)) && (LitInt(4) < Seq#Length(v_25))));
  res_11 := (((((v_26 < Unbox_Int(Seq#Index(v_25, LitInt(0)))) && (v_26 < Unbox_Int(Seq#Index(v_25, LitInt(1))))) || (LitInt(0) < Div(Unbox_Int(Seq#Index(v_25, LitInt(2))), v_26))) || (LitInt(0) < Unbox_Int(Seq#Index(v_25, LitInt(3))))) || (LitInt(0) < Unbox_Int(Seq#Index(v_25, LitInt(4)))));
  assume (_module.__default.Literals(v_25, v_26) == res_11);
}

procedure {:verboseName "LiteralImplies (well-formedness)"} CheckWellformed$$_module.__default.LiteralImplies(v_27: Seq, v_28: int)
{
  var res_12: bool;
  assert {:msg "index out of range"} ((0 <= LitInt(0)) && (LitInt(0) < Seq#Length(v_27)));
  assert {:msg "index out of range"} ((v_28 < Unbox_Int(Seq#Index(v_27, LitInt(0)))) ==> ((0 <= LitInt(1)) && (LitInt(1) < Seq#Length(v_27))));
  assert {:msg "index out of range"} (((v_28 < Unbox_Int(Seq#Index(v_27, LitInt(0)))) ==> (v_28 < Unbox_Int(Seq#Index(v_27, LitInt(1))))) ==> ((0 <= LitInt(2)) && (LitInt(2) < Seq#Length(v_27))));
  assert {:msg "possible division by zero"} (((v_28 < Unbox_Int(Seq#Index(v_27, LitInt(0)))) ==> (v_28 < Unbox_Int(Seq#Index(v_27, LitInt(1))))) ==> (v_28 != 0));
  assert {:msg "index out of range"} ((((v_28 < Unbox_Int(Seq#Index(v_27, LitInt(0)))) ==> (v_28 < Unbox_Int(Seq#Index(v_27, LitInt(1))))) && (LitInt(0) < Div(Unbox_Int(Seq#Index(v_27, LitInt(2))), v_28))) ==> ((0 <= LitInt(3)) && (LitInt(3) < Seq#Length(v_27))));
  assert {:msg "function precondition could not be proved"} ((((v_28 < Unbox_Int(Seq#Index(v_27, LitInt(0)))) ==> (v_28 < Unbox_Int(Seq#Index(v_27, LitInt(1))))) && (LitInt(0) < Div(Unbox_Int(Seq#Index(v_27, LitInt(2))), v_28))) ==> _module.__default.P#pre(Unbox_Int(Seq#Index(v_27, LitInt(3)))));
  assume (((v_28 < Unbox_Int(Seq#Index(v_27, LitInt(0)))) ==> (v_28 < Unbox_Int(Seq#Index(v_27, LitInt(1))))) ==> ((LitInt(0) < Div(Unbox_Int(Seq#Index(v_27, LitInt(2))), v_28)) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_27, LitInt(3))))));
  res_12 := ((((v_28 < Unbox_Int(Seq#Index(v_27, LitInt(0)))) ==> (v_28 < Unbox_Int(Seq#Index(v_27, LitInt(1))))) && (LitInt(0) < Div(Unbox_Int(Seq#Index(v_27, LitInt(2))), v_28))) && _module.__default.P(Unbox_Int(Seq#Index(v_27, LitInt(3)))));
  assume (_module.__default.LiteralImplies(v_27, v_28) == res_12);
}

procedure {:verboseName "NegatedSpine (well-formedness)"} CheckWellformed$$_module.__default.NegatedSpine(v_29: Seq, v_30: int)
{
  var res_13: bool;
  assert {:msg "index out of range"} ((0 <= LitInt(0)) && (LitInt(0) < Seq#Length(v_29)));
  assert {:msg "index out of range"} (!(!((v_30 < Unbox_Int(Seq#Index(v_29, LitInt(0)))))) ==> ((0 <= LitInt(1)) && (LitInt(1) < Seq#Length(v_29))));
  assert {:msg "index out of range"} (!((!((v_30 < Unbox_Int(Seq#Index(v_29, LitInt(0))))) || !((v_30 < Unbox_Int(Seq#Index(v_29, LitInt(1))))))) ==> ((0 <= LitInt(2)) && (LitInt(2) < Seq#Length(v_29))));
  assert {:msg "function precondition could not be proved"} (!((!((v_30 < Unbox_Int(Seq#Index(v_29, LitInt(0))))) || !((v_30 < Unbox_Int(Seq#Index(v_29, LitInt(1))))))) ==> _module.__default.P#pre(Unbox_Int(Seq#Index(v_29, LitInt(2)))));
  assume ((v_30 < Unbox_Int(Seq#Index(v_29, LitInt(0)))) ==> ((v_30 < Unbox_Int(Seq#Index(v_29, LitInt(1)))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_29, LitInt(2))))));
  assert {:msg "index out of range"} (!(((!((v_30 < Unbox_Int(Seq#Index(v_29, LitInt(0))))) || !((v_30 < Unbox_Int(Seq#Index(v_29, LitInt(1)))))) || !(_module.__default.P(Unbox_Int(Seq#Index(v_29, LitInt(2))))))) ==> ((0 <= LitInt(3)) && (LitInt(3) < Seq#Length(v_29))));
  assume ((v_30 < Unbox_Int(Seq#Index(v_29, LitInt(0)))) ==> ((v_30 < Unbox_Int(Seq#Index(v_29, LitInt(1)))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_29, LitInt(2))))));
  res_13 := (((!((v_30 < Unbox_Int(Seq#Index(v_29, LitInt(0))))) || !((v_30 < Unbox_Int(Seq#Index(v_29, LitInt(1)))))) || !(_module.__default.P(Unbox_Int(Seq#Index(v_29, LitInt(2)))))) || (LitInt(0) < Unbox_Int(Seq#Index(v_29, LitInt(3)))));
  assume (_module.__default.NegatedSpine(v_29, v_30) == res_13);
}

procedure {:verboseName "Quantified (well-formedness)"} CheckWellformed$$_module.__default.Quantified(v_31: Seq, v_32: int, v_33: int)
{
  var res_14: bool;
  assert {:msg "index out of range"} ((LitInt(3) < Seq#Length(v_31)) ==> (forall wq_96: int :: (((LitInt(0) <= wq_96) && (wq_96 < Seq#Length(v_31))) ==> ((0 <= wq_96) && (wq_96 < Seq#Length(v_31))))));
  assert {:msg "possible division by zero"} ((LitInt(3) < Seq#Length(v_31)) ==> (forall wq_96: int :: (((LitInt(0) <= wq_96) && (wq_96 < Seq#Length(v_31))) ==> (v_32 != 0))));
  assert {:msg "index out of range"} (((LitInt(3) < Seq#Length(v_31)) && (forall q_96: int :: { Seq#Index(v_31, q_96) } (((LitInt(0) <= q_96) && (q_96 < Seq#Length(v_31))) ==> (v_33 < Div(Unbox_Int(Seq#Index(v_31, q_96)), v_32))))) ==> ((0 <= LitInt(0)) && (LitInt(0) < Seq#Length(v_31))));
  assert {:msg "index out of range"} ((((LitInt(3) < Seq#Length(v_31)) && (forall q_96: int :: { Seq#Index(v_31, q_96) } (((LitInt(0) <= q_96) && (q_96 < Seq#Length(v_31))) ==> (v_33 < Div(Unbox_Int(Seq#Index(v_31, q_96)), v_32))))) && (v_32 < Unbox_Int(Seq#Index(v_31, LitInt(0))))) ==> (forall wq_97: int :: (((LitInt(0) <= wq_97) && (wq_97 < Seq#Length(v_31))) ==> ((0 <= wq_97) && (wq_97 < Seq#Length(v_31))))));
  assert {:msg "possible division by zero"} ((((LitInt(3) < Seq#Length(v_31)) && (forall q_96: int :: { Seq#Index(v_31, q_96) } (((LitInt(0) <= q_96) && (q_96 < Seq#Length(v_31))) ==> (v_33 < Div(Unbox_Int(Seq#Index(v_31, q_96)), v_32))))) && (v_32 < Unbox_Int(Seq#Index(v_31, LitInt(0))))) ==> (forall wq_97: int :: (((LitInt(0) <= wq_97) && (wq_97 < Seq#Length(v_31))) ==> (v_32 != 0))));
  assert {:msg "index out of range"} (((((LitInt(3) < Seq#Length(v_31)) && (forall q_96: int :: { Seq#Index(v_31, q_96) } (((LitInt(0) <= q_96) && (q_96 < Seq#Length(v_31))) ==> (v_33 < Div(Unbox_Int(Seq#Index(v_31, q_96)), v_32))))) && (v_32 < Unbox_Int(Seq#Index(v_31, LitInt(0))))) && (exists q_97: int :: { Seq#Index(v_31, q_97) } (((LitInt(0) <= q_97) && (q_97 < Seq#Length(v_31))) && (Mod(Unbox_Int(Seq#Index(v_31, q_97)), v_32) == LitInt(0))))) ==> ((0 <= LitInt(1)) && (LitInt(1) < Seq#Length(v_31))));
  assert {:msg "function precondition could not be proved"} (((((LitInt(3) < Seq#Length(v_31)) && (forall q_96: int :: { Seq#Index(v_31, q_96) } (((LitInt(0) <= q_96) && (q_96 < Seq#Length(v_31))) ==> (v_33 < Div(Unbox_Int(Seq#Index(v_31, q_96)), v_32))))) && (v_32 < Unbox_Int(Seq#Index(v_31, LitInt(0))))) && (exists q_97: int :: { Seq#Index(v_31, q_97) } (((LitInt(0) <= q_97) && (q_97 < Seq#Length(v_31))) && (Mod(Unbox_Int(Seq#Index(v_31, q_97)), v_32) == LitInt(0))))) ==> _module.__default.P#pre(Unbox_Int(Seq#Index(v_31, LitInt(1)))));
  assume ((LitInt(3) < Seq#Length(v_31)) ==> ((forall q_96: int :: { Seq#Index(v_31, q_96) } (((LitInt(0) <= q_96) && (q_96 < Seq#Length(v_31))) ==> (v_33 < Div(Unbox_Int(Seq#Index(v_31, q_96)), v_32)))) ==> ((v_32 < Unbox_Int(Seq#Index(v_31, LitInt(0)))) ==> ((exists q_97: int :: { Seq#Index(v_31, q_97) } (((LitInt(0) <= q_97) && (q_97 < Seq#Length(v_31))) && (Mod(Unbox_Int(Seq#Index(v_31, q_97)), v_32) == LitInt(0)))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_31, LitInt(1))))))));
  assert {:msg "index out of range"} ((((((LitInt(3) < Seq#Length(v_31)) && (forall q_96: int :: { Seq#Index(v_31, q_96) } (((LitInt(0) <= q_96) && (q_96 < Seq#Length(v_31))) ==> (v_33 < Div(Unbox_Int(Seq#Index(v_31, q_96)), v_32))))) && (v_32 < Unbox_Int(Seq#Index(v_31, LitInt(0))))) && (exists q_97: int :: { Seq#Index(v_31, q_97) } (((LitInt(0) <= q_97) && (q_97 < Seq#Length(v_31))) && (Mod(Unbox_Int(Seq#Index(v_31, q_97)), v_32) == LitInt(0))))) && _module.__default.P(Unbox_Int(Seq#Index(v_31, LitInt(1))))) ==> ((0 <= LitInt(2)) && (LitInt(2) < Seq#Length(v_31))));
  assume ((LitInt(3) < Seq#Length(v_31)) ==> ((forall q_96: int :: { Seq#Index(v_31, q_96) } (((LitInt(0) <= q_96) && (q_96 < Seq#Length(v_31))) ==> (v_33 < Div(Unbox_Int(Seq#Index(v_31, q_96)), v_32)))) ==> ((v_32 < Unbox_Int(Seq#Index(v_31, LitInt(0)))) ==> ((exists q_97: int :: { Seq#Index(v_31, q_97) } (((LitInt(0) <= q_97) && (q_97 < Seq#Length(v_31))) && (Mod(Unbox_Int(Seq#Index(v_31, q_97)), v_32) == LitInt(0)))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_31, LitInt(1))))))));
  assert {:msg "possible division by zero"} ((((((LitInt(3) < Seq#Length(v_31)) && (forall q_96: int :: { Seq#Index(v_31, q_96) } (((LitInt(0) <= q_96) && (q_96 < Seq#Length(v_31))) ==> (v_33 < Div(Unbox_Int(Seq#Index(v_31, q_96)), v_32))))) && (v_32 < Unbox_Int(Seq#Index(v_31, LitInt(0))))) && (exists q_97: int :: { Seq#Index(v_31, q_97) } (((LitInt(0) <= q_97) && (q_97 < Seq#Length(v_31))) && (Mod(Unbox_Int(Seq#Index(v_31, q_97)), v_32) == LitInt(0))))) && _module.__default.P(Unbox_Int(Seq#Index(v_31, LitInt(1))))) ==> (v_33 != 0));
  assume ((LitInt(3) < Seq#Length(v_31)) ==> ((forall q_96: int :: { Seq#Index(v_31, q_96) } (((LitInt(0) <= q_96) && (q_96 < Seq#Length(v_31))) ==> (v_33 < Div(Unbox_Int(Seq#Index(v_31, q_96)), v_32)))) ==> ((v_32 < Unbox_Int(Seq#Index(v_31, LitInt(0)))) ==> ((exists q_97: int :: { Seq#Index(v_31, q_97) } (((LitInt(0) <= q_97) && (q_97 < Seq#Length(v_31))) && (Mod(Unbox_Int(Seq#Index(v_31, q_97)), v_32) == LitInt(0)))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_31, LitInt(1))))))));
  res_14 := ((((((LitInt(3) < Seq#Length(v_31)) && (forall q_96: int :: { Seq#Index(v_31, q_96) } (((LitInt(0) <= q_96) && (q_96 < Seq#Length(v_31))) ==> (v_33 < Div(Unbox_Int(Seq#Index(v_31, q_96)), v_32))))) && (v_32 < Unbox_Int(Seq#Index(v_31, LitInt(0))))) && (exists q_97: int :: { Seq#Index(v_31, q_97) } (((LitInt(0) <= q_97) && (q_97 < Seq#Length(v_31))) && (Mod(Unbox_Int(Seq#Index(v_31, q_97)), v_32) == LitInt(0))))) && _module.__default.P(Unbox_Int(Seq#Index(v_31, LitInt(1))))) && (LitInt(0) < Div(Unbox_Int(Seq#Index(v_31, LitInt(2))), v_33)));
  assume (_module.__default.Quantified(v_31, v_32, v_33) == res_14);
}

procedure {:verboseName "QuantifiedOr (well-formedness)"} CheckWellformed$$_module.__default.QuantifiedOr(v_34: Seq, v_35: int, v_36: int)
{
  var res_15: bool;
  assert {:msg "index out of range"} (forall wq_98: int :: (((LitInt(0) <= wq_98) && (wq_98 < Seq#Length(v_34))) ==> ((0 <= wq_98) && (wq_98 < Seq#Length(v_34)))));
  assert {:msg "possible division by zero"} (forall wq_98: int :: (((LitInt(0) <= wq_98) && (wq_98 < Seq#Length(v_34))) ==> (v_35 != 0)));
  assert {:msg "index out of range"} (!((exists q_98: int :: { Seq#Index(v_34, q_98) } (((LitInt(0) <= q_98) && (q_98 < Seq#Length(v_34))) && (Mod(Unbox_Int(Seq#Index(v_34, q_98)), v_35) == LitInt(0))))) ==> ((0 <= LitInt(0)) && (LitInt(0) < Seq#Length(v_34))));
  assert {:msg "index out of range"} (!(((exists q_98: int :: { Seq#Index(v_34, q_98) } (((LitInt(0) <= q_98) && (q_98 < Seq#Length(v_34))) && (Mod(Unbox_Int(Seq#Index(v_34, q_98)), v_35) == LitInt(0)))) || (v_35 < Unbox_Int(Seq#Index(v_34, LitInt(0)))))) ==> (forall wq_99: int :: (((LitInt(0) <= wq_99) && (wq_99 < Seq#Length(v_34))) ==> ((0 <= wq_99) && (wq_99 < Seq#Length(v_34))))));
  assert {:msg "possible division by zero"} (!(((exists q_98: int :: { Seq#Index(v_34, q_98) } (((LitInt(0) <= q_98) && (q_98 < Seq#Length(v_34))) && (Mod(Unbox_Int(Seq#Index(v_34, q_98)), v_35) == LitInt(0)))) || (v_35 < Unbox_Int(Seq#Index(v_34, LitInt(0)))))) ==> (forall wq_99: int :: (((LitInt(0) <= wq_99) && (wq_99 < Seq#Length(v_34))) ==> (v_35 != 0))));
  assert {:msg "index out of range"} (!((((exists q_98: int :: { Seq#Index(v_34, q_98) } (((LitInt(0) <= q_98) && (q_98 < Seq#Length(v_34))) && (Mod(Unbox_Int(Seq#Index(v_34, q_98)), v_35) == LitInt(0)))) || (v_35 < Unbox_Int(Seq#Index(v_34, LitInt(0))))) || (forall q_99: int :: { Seq#Index(v_34, q_99) } (((LitInt(0) <= q_99) && (q_99 < Seq#Length(v_34))) ==> (v_36 < Div(Unbox_Int(Seq#Index(v_34, q_99)), v_35)))))) ==> ((0 <= LitInt(1)) && (LitInt(1) < Seq#Length(v_34))));
  assert {:msg "function precondition could not be proved"} (!((((exists q_98: int :: { Seq#Index(v_34, q_98) } (((LitInt(0) <= q_98) && (q_98 < Seq#Length(v_34))) && (Mod(Unbox_Int(Seq#Index(v_34, q_98)), v_35) == LitInt(0)))) || (v_35 < Unbox_Int(Seq#Index(v_34, LitInt(0))))) || (forall q_99: int :: { Seq#Index(v_34, q_99) } (((LitInt(0) <= q_99) && (q_99 < Seq#Length(v_34))) ==> (v_36 < Div(Unbox_Int(Seq#Index(v_34, q_99)), v_35)))))) ==> _module.__default.P#pre(Unbox_Int(Seq#Index(v_34, LitInt(1)))));
  assume (!((exists q_98: int :: { Seq#Index(v_34, q_98) } (((LitInt(0) <= q_98) && (q_98 < Seq#Length(v_34))) && (Mod(Unbox_Int(Seq#Index(v_34, q_98)), v_35) == LitInt(0))))) ==> (!((v_35 < Unbox_Int(Seq#Index(v_34, LitInt(0))))) ==> (!((forall q_99: int :: { Seq#Index(v_34, q_99) } (((LitInt(0) <= q_99) && (q_99 < Seq#Length(v_34))) ==> (v_36 < Div(Unbox_Int(Seq#Index(v_34, q_99)), v_35))))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_34, LitInt(1)))))));
  res_15 := ((((exists q_98: int :: { Seq#Index(v_34, q_98) } (((LitInt(0) <= q_98) && (q_98 < Seq#Length(v_34))) && (Mod(Unbox_Int(Seq#Index(v_34, q_98)), v_35) == LitInt(0)))) || (v_35 < Unbox_Int(Seq#Index(v_34, LitInt(0))))) || (forall q_99: int :: { Seq#Index(v_34, q_99) } (((LitInt(0) <= q_99) && (q_99 < Seq#Length(v_34))) ==> (v_36 < Div(Unbox_Int(Seq#Index(v_34, q_99)), v_35))))) || _module.__default.P(Unbox_Int(Seq#Index(v_34, LitInt(1)))));
  assume (_module.__default.QuantifiedOr(v_34, v_35, v_36) == res_15);
}

procedure {:verboseName "Lets (well-formedness)"} CheckWellformed$$_module.__default.Lets(v_37: Seq, v_38: int, v_39: int)
{
  var res_16: bool;
  assert {:msg "index out of range"} ((0 <= LitInt(0)) && (LitInt(0) < Seq#Length(v_37)));
  assert {:msg "possible division by zero"} (var wlet_100 := Unbox_Int(Seq#Index(v_37, LitInt(0))); (v_38 != 0));
  assert {:msg "index out of range"} ((var let_100 := Unbox_Int(Seq#Index(v_37, LitInt(0))); (LitInt(0) < Div(let_100, v_38))) ==> ((0 <= LitInt(1)) && (LitInt(1) < Seq#Length(v_37))));
  assert {:msg "index out of range"} (((var let_100 := Unbox_Int(Seq#Index(v_37, LitInt(0))); (LitInt(0) < Div(let_100, v_38))) && (v_38 < Unbox_Int(Seq#Index(v_37, LitInt(1))))) ==> ((0 <= LitInt(2)) && (LitInt(2) < Seq#Length(v_37))));
  assert {:msg "possible division by zero"} (((var let_100 := Unbox_Int(Seq#Index(v_37, LitInt(0))); (LitInt(0) < Div(let_100, v_38))) && (v_38 < Unbox_Int(Seq#Index(v_37, LitInt(1))))) ==> (var wlet_101 := Unbox_Int(Seq#Index(v_37, LitInt(2))), wlet_102 := v_39; (wlet_102 != 0)));
  assert {:msg "index out of range"} ((((var let_100 := Unbox_Int(Seq#Index(v_37, LitInt(0))); (LitInt(0) < Div(let_100, v_38))) && (v_38 < Unbox_Int(Seq#Index(v_37, LitInt(1))))) && (var let_101 := Unbox_Int(Seq#Index(v_37, LitInt(2))), let_102 := v_39; (LitInt(0) < Div(let_101, let_102)))) ==> ((0 <= LitInt(3)) && (LitInt(3) < Seq#Length(v_37))));
  assert {:msg "function precondition could not be proved"} ((((var let_100 := Unbox_Int(Seq#Index(v_37, LitInt(0))); (LitInt(0) < Div(let_100, v_38))) && (v_38 < Unbox_Int(Seq#Index(v_37, LitInt(1))))) && (var let_101 := Unbox_Int(Seq#Index(v_37, LitInt(2))), let_102 := v_39; (LitInt(0) < Div(let_101, let_102)))) ==> _module.__default.P#pre(Unbox_Int(Seq#Index(v_37, LitInt(3)))));
  assume ((var let_100 := Unbox_Int(Seq#Index(v_37, LitInt(0))); (LitInt(0) < Div(let_100, v_38))) ==> ((v_38 < Unbox_Int(Seq#Index(v_37, LitInt(1)))) ==> ((var let_101 := Unbox_Int(Seq#Index(v_37, LitInt(2))), let_102 := v_39; (LitInt(0) < Div(let_101, let_102))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_37, LitInt(3)))))));
  assert {:msg "index out of range"} (((((var let_100 := Unbox_Int(Seq#Index(v_37, LitInt(0))); (LitInt(0) < Div(let_100, v_38))) && (v_38 < Unbox_Int(Seq#Index(v_37, LitInt(1))))) && (var let_101 := Unbox_Int(Seq#Index(v_37, LitInt(2))), let_102 := v_39; (LitInt(0) < Div(let_101, let_102)))) && _module.__default.P(Unbox_Int(Seq#Index(v_37, LitInt(3))))) ==> ((0 <= LitInt(4)) && (LitInt(4) < Seq#Length(v_37))));
  assume ((var let_100 := Unbox_Int(Seq#Index(v_37, LitInt(0))); (LitInt(0) < Div(let_100, v_38))) ==> ((v_38 < Unbox_Int(Seq#Index(v_37, LitInt(1)))) ==> ((var let_101 := Unbox_Int(Seq#Index(v_37, LitInt(2))), let_102 := v_39; (LitInt(0) < Div(let_101, let_102))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_37, LitInt(3)))))));
  res_16 := (((((var let_100 := Unbox_Int(Seq#Index(v_37, LitInt(0))); (LitInt(0) < Div(let_100, v_38))) && (v_38 < Unbox_Int(Seq#Index(v_37, LitInt(1))))) && (var let_101 := Unbox_Int(Seq#Index(v_37, LitInt(2))), let_102 := v_39; (LitInt(0) < Div(let_101, let_102)))) && _module.__default.P(Unbox_Int(Seq#Index(v_37, LitInt(3))))) && (LitInt(0) < Unbox_Int(Seq#Index(v_37, LitInt(4)))));
  assume (_module.__default.Lets(v_37, v_38, v_39) == res_16);
}

procedure {:verboseName "SuchThatFirst (well-formedness)"} CheckWellformed$$_module.__default.SuchThatFirst(v_40: Seq, v_41: int)
{
  var res_17: bool;
  assert {:msg "cannot establish the existence of LHS values that satisfy the such-that predicate"} ((v_41 < (v_41 + 1)) || ((v_41 < 0) || (exists wst_103: int :: (v_41 < wst_103))));
  assert {:msg "possible division by zero"} (forall wst_103: int :: ((v_41 < wst_103) ==> (v_41 != 0)));
  assert {:msg "index out of range"} ((LitInt(0) < Div(LetST_13(v_41), v_41)) ==> ((0 <= LitInt(1)) && (LitInt(1) < Seq#Length(v_40))));
  assert {:msg "index out of range"} (((LitInt(0) < Div(LetST_14(v_41), v_41)) && (v_41 < Unbox_Int(Seq#Index(v_40, LitInt(1))))) ==> ((0 <= LitInt(2)) && (LitInt(2) < Seq#Length(v_40))));
  assert {:msg "function precondition could not be proved"} (((LitInt(0) < Div(LetST_14(v_41), v_41)) && (v_41 < Unbox_Int(Seq#Index(v_40, LitInt(1))))) ==> _module.__default.P#pre(Unbox_Int(Seq#Index(v_40, LitInt(2)))));
  assume ((LitInt(0) < Div(LetST_16(v_41), v_41)) ==> ((v_41 < Unbox_Int(Seq#Index(v_40, LitInt(1)))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_40, LitInt(2))))));
  assert {:msg "index out of range"} ((((LitInt(0) < Div(LetST_16(v_41), v_41)) && (v_41 < Unbox_Int(Seq#Index(v_40, LitInt(1))))) && _module.__default.P(Unbox_Int(Seq#Index(v_40, LitInt(2))))) ==> ((0 <= LitInt(3)) && (LitInt(3) < Seq#Length(v_40))));
  assume ((LitInt(0) < Div(LetST_16(v_41), v_41)) ==> ((v_41 < Unbox_Int(Seq#Index(v_40, LitInt(1)))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_40, LitInt(2))))));
  assert {:msg "possible division by zero"} ((((LitInt(0) < Div(LetST_16(v_41), v_41)) && (v_41 < Unbox_Int(Seq#Index(v_40, LitInt(1))))) && _module.__default.P(Unbox_Int(Seq#Index(v_40, LitInt(2))))) ==> (v_41 != 0));
  assume ((LitInt(0) < Div(LetST_17(v_41), v_41)) ==> ((v_41 < Unbox_Int(Seq#Index(v_40, LitInt(1)))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_40, LitInt(2))))));
  res_17 := ((((LitInt(0) < Div(LetST_17(v_41), v_41)) && (v_41 < Unbox_Int(Seq#Index(v_40, LitInt(1))))) && _module.__default.P(Unbox_Int(Seq#Index(v_40, LitInt(2))))) && (LitInt(0) < Div(Unbox_Int(Seq#Index(v_40, LitInt(3))), v_41)));
  assume (_module.__default.SuchThatFirst(v_40, v_41) == res_17);
}

procedure {:verboseName "SuchThatMiddle (well-formedness)"} CheckWellformed$$_module.__default.SuchThatMiddle(v_42: Seq, v_43: int)
{
  var res_18: bool;
  assert {:msg "index out of range"} ((0 <= LitInt(0)) && (LitInt(0) < Seq#Length(v_42)));
  assert {:msg "index out of range"} ((v_43 < Unbox_Int(Seq#Index(v_42, LitInt(0)))) ==> ((0 <= LitInt(1)) && (LitInt(1) < Seq#Length(v_42))));
  assert {:msg "cannot establish the existence of LHS values that satisfy the such-that predicate"} (((v_43 < Unbox_Int(Seq#Index(v_42, LitInt(0)))) && (v_43 < Unbox_Int(Seq#Index(v_42, LitInt(1))))) ==> ((v_43 < (v_43 + 1)) || ((v_43 < 0) || (exists wst_104: int :: (v_43 < wst_104)))));
  assert {:msg "possible division by zero"} (((v_43 < Unbox_Int(Seq#Index(v_42, LitInt(0)))) && (v_43 < Unbox_Int(Seq#Index(v_42, LitInt(1))))) ==> (forall wst_104: int :: ((v_43 < wst_104) ==> (v_43 != 0))));
  assert {:msg "index out of range"} ((((v_43 < Unbox_Int(Seq#Index(v_42, LitInt(0)))) && (v_43 < Unbox_Int(Seq#Index(v_42, LitInt(1))))) && (LitInt(0) < Div(LetST_19(v_43), v_43))) ==> ((0 <= LitInt(2)) && (LitInt(2) < Seq#Length(v_42))));
  assert {:msg "function precondition could not be proved"} ((((v_43 < Unbox_Int(Seq#Index(v_42, LitInt(0)))) && (v_43 < Unbox_Int(Seq#Index(v_42, LitInt(1))))) && (LitInt(0) < Div(LetST_19(v_43), v_43))) ==> _module.__default.P#pre(Unbox_Int(Seq#Index(v_42, LitInt(2)))));
  assume ((v_43 < Unbox_Int(Seq#Index(v_42, LitInt(0)))) ==> ((v_43 < Unbox_Int(Seq#Index(v_42, LitInt(1)))) ==> ((LitInt(0) < Div(LetST_21(v_43), v_43)) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_42, LitInt(2)))))));
  assert {:msg "index out of range"} (((((v_43 < Unbox_Int(Seq#Index(v_42, LitInt(0)))) && (v_43 < Unbox_Int(Seq#Index(v_42, LitInt(1))))) && (LitInt(0) < Div(LetST_21(v_43), v_43))) && _module.__default.P(Unbox_Int(Seq#Index(v_42, LitInt(2))))) ==> ((0 <= LitInt(3)) && (LitInt(3) < Seq#Length(v_42))));
  assume ((v_43 < Unbox_Int(Seq#Index(v_42, LitInt(0)))) ==> ((v_43 < Unbox_Int(Seq#Index(v_42, LitInt(1)))) ==> ((LitInt(0) < Div(LetST_21(v_43), v_43)) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_42, LitInt(2)))))));
  assert {:msg "possible division by zero"} (((((v_43 < Unbox_Int(Seq#Index(v_42, LitInt(0)))) && (v_43 < Unbox_Int(Seq#Index(v_42, LitInt(1))))) && (LitInt(0) < Div(LetST_21(v_43), v_43))) && _module.__default.P(Unbox_Int(Seq#Index(v_42, LitInt(2))))) ==> (v_43 != 0));
  assume ((v_43 < Unbox_Int(Seq#Index(v_42, LitInt(0)))) ==> ((v_43 < Unbox_Int(Seq#Index(v_42, LitInt(1)))) ==> ((LitInt(0) < Div(LetST_22(v_43), v_43)) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_42, LitInt(2)))))));
  res_18 := (((((v_43 < Unbox_Int(Seq#Index(v_42, LitInt(0)))) && (v_43 < Unbox_Int(Seq#Index(v_42, LitInt(1))))) && (LitInt(0) < Div(LetST_22(v_43), v_43))) && _module.__default.P(Unbox_Int(Seq#Index(v_42, LitInt(2))))) && (LitInt(0) < Div(Unbox_Int(Seq#Index(v_42, LitInt(3))), v_43)));
  assume (_module.__default.SuchThatMiddle(v_42, v_43) == res_18);
}

procedure {:verboseName "SuchThatLast (well-formedness)"} CheckWellformed$$_module.__default.SuchThatLast(v_44: Seq, v_45: int)
{
  var res_19: bool;
  assert {:msg "index out of range"} ((0 <= LitInt(0)) && (LitInt(0) < Seq#Length(v_44)));
  assert {:msg "index out of range"} (!((v_45 < Unbox_Int(Seq#Index(v_44, LitInt(0))))) ==> ((0 <= LitInt(1)) && (LitInt(1) < Seq#Length(v_44))));
  assert {:msg "index out of range"} (!(((v_45 < Unbox_Int(Seq#Index(v_44, LitInt(0)))) || (v_45 < Unbox_Int(Seq#Index(v_44, LitInt(1)))))) ==> ((0 <= LitInt(2)) && (LitInt(2) < Seq#Length(v_44))));
  assert {:msg "function precondition could not be proved"} (!(((v_45 < Unbox_Int(Seq#Index(v_44, LitInt(0)))) || (v_45 < Unbox_Int(Seq#Index(v_44, LitInt(1)))))) ==> _module.__default.P#pre(Unbox_Int(Seq#Index(v_44, LitInt(2)))));
  assume (!((v_45 < Unbox_Int(Seq#Index(v_44, LitInt(0))))) ==> (!((v_45 < Unbox_Int(Seq#Index(v_44, LitInt(1))))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_44, LitInt(2))))));
  assert {:msg "cannot establish the existence of LHS values that satisfy the such-that predicate"} (!((((v_45 < Unbox_Int(Seq#Index(v_44, LitInt(0)))) || (v_45 < Unbox_Int(Seq#Index(v_44, LitInt(1))))) || _module.__default.P(Unbox_Int(Seq#Index(v_44, LitInt(2)))))) ==> ((v_45 < (v_45 + 1)) || ((v_45 < 0) || (exists wst_105: int :: (v_45 < wst_105)))));
  assume (!((v_45 < Unbox_Int(Seq#Index(v_44, LitInt(0))))) ==> (!((v_45 < Unbox_Int(Seq#Index(v_44, LitInt(1))))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_44, LitInt(2))))));
  assert {:msg "possible division by zero"} (!((((v_45 < Unbox_Int(Seq#Index(v_44, LitInt(0)))) || (v_45 < Unbox_Int(Seq#Index(v_44, LitInt(1))))) || _module.__default.P(Unbox_Int(Seq#Index(v_44, LitInt(2)))))) ==> (forall wst_105: int :: ((v_45 < wst_105) ==> (v_45 != 0))));
  assume (!((v_45 < Unbox_Int(Seq#Index(v_44, LitInt(0))))) ==> (!((v_45 < Unbox_Int(Seq#Index(v_44, LitInt(1))))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_44, LitInt(2))))));
  res_19 := ((((v_45 < Unbox_Int(Seq#Index(v_44, LitInt(0)))) || (v_45 < Unbox_Int(Seq#Index(v_44, LitInt(1))))) || _module.__default.P(Unbox_Int(Seq#Index(v_44, LitInt(2))))) || (LitInt(0) < Div(LetST_25(v_45), v_45)));
  assume (_module.__default.SuchThatLast(v_44, v_45) == res_19);
}

procedure {:verboseName "CompFirst (well-formedness)"} CheckWellformed$$_module.__default.CompFirst(v_46: Seq, v_47: int)
{
  var res_20: bool;
  assert {:msg "index out of range"} ((LitInt(0) < Set#Card(Comp_27(v_47))) ==> ((0 <= LitInt(1)) && (LitInt(1) < Seq#Length(v_46))));
  assert {:msg "index out of range"} (((LitInt(0) < Set#Card(Comp_28(v_47))) && (v_47 < Unbox_Int(Seq#Index(v_46, LitInt(1))))) ==> ((0 <= LitInt(2)) && (LitInt(2) < Seq#Length(v_46))));
  assert {:msg "function precondition could not be proved"} (((LitInt(0) < Set#Card(Comp_28(v_47))) && (v_47 < Unbox_Int(Seq#Index(v_46, LitInt(1))))) ==> _module.__default.P#pre(Unbox_Int(Seq#Index(v_46, LitInt(2)))));
  assume ((LitInt(0) < Set#Card(Comp_30(v_47))) ==> ((v_47 < Unbox_Int(Seq#Index(v_46, LitInt(1)))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_46, LitInt(2))))));
  assert {:msg "index out of range"} ((((LitInt(0) < Set#Card(Comp_30(v_47))) && (v_47 < Unbox_Int(Seq#Index(v_46, LitInt(1))))) && _module.__default.P(Unbox_Int(Seq#Index(v_46, LitInt(2))))) ==> ((0 <= LitInt(3)) && (LitInt(3) < Seq#Length(v_46))));
  assume ((LitInt(0) < Set#Card(Comp_30(v_47))) ==> ((v_47 < Unbox_Int(Seq#Index(v_46, LitInt(1)))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_46, LitInt(2))))));
  assert {:msg "possible division by zero"} ((((LitInt(0) < Set#Card(Comp_30(v_47))) && (v_47 < Unbox_Int(Seq#Index(v_46, LitInt(1))))) && _module.__default.P(Unbox_Int(Seq#Index(v_46, LitInt(2))))) ==> (v_47 != 0));
  assume ((LitInt(0) < Set#Card(Comp_31(v_47))) ==> ((v_47 < Unbox_Int(Seq#Index(v_46, LitInt(1)))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_46, LitInt(2))))));
  res_20 := ((((LitInt(0) < Set#Card(Comp_31(v_47))) && (v_47 < Unbox_Int(Seq#Index(v_46, LitInt(1))))) && _module.__default.P(Unbox_Int(Seq#Index(v_46, LitInt(2))))) && (LitInt(0) < Div(Unbox_Int(Seq#Index(v_46, LitInt(3))), v_47)));
  assume (_module.__default.CompFirst(v_46, v_47) == res_20);
}

procedure {:verboseName "CompMiddle (well-formedness)"} CheckWellformed$$_module.__default.CompMiddle(v_48: Seq, v_49: int)
{
  var res_21: bool;
  assert {:msg "index out of range"} ((0 <= LitInt(0)) && (LitInt(0) < Seq#Length(v_48)));
  assert {:msg "index out of range"} (((v_49 < Unbox_Int(Seq#Index(v_48, LitInt(0)))) && (LitInt(0) < Set#Card(Comp_33(v_49)))) ==> ((0 <= LitInt(1)) && (LitInt(1) < Seq#Length(v_48))));
  assert {:msg "index out of range"} ((((v_49 < Unbox_Int(Seq#Index(v_48, LitInt(0)))) && (LitInt(0) < Set#Card(Comp_34(v_49)))) && (v_49 < Unbox_Int(Seq#Index(v_48, LitInt(1))))) ==> ((0 <= LitInt(2)) && (LitInt(2) < Seq#Length(v_48))));
  assert {:msg "function precondition could not be proved"} ((((v_49 < Unbox_Int(Seq#Index(v_48, LitInt(0)))) && (LitInt(0) < Set#Card(Comp_34(v_49)))) && (v_49 < Unbox_Int(Seq#Index(v_48, LitInt(1))))) ==> _module.__default.P#pre(Unbox_Int(Seq#Index(v_48, LitInt(2)))));
  assume ((v_49 < Unbox_Int(Seq#Index(v_48, LitInt(0)))) ==> ((LitInt(0) < Set#Card(Comp_36(v_49))) ==> ((v_49 < Unbox_Int(Seq#Index(v_48, LitInt(1)))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_48, LitInt(2)))))));
  assert {:msg "index out of range"} (((((v_49 < Unbox_Int(Seq#Index(v_48, LitInt(0)))) && (LitInt(0) < Set#Card(Comp_36(v_49)))) && (v_49 < Unbox_Int(Seq#Index(v_48, LitInt(1))))) && _module.__default.P(Unbox_Int(Seq#Index(v_48, LitInt(2))))) ==> ((0 <= LitInt(3)) && (LitInt(3) < Seq#Length(v_48))));
  assume ((v_49 < Unbox_Int(Seq#Index(v_48, LitInt(0)))) ==> ((LitInt(0) < Set#Card(Comp_36(v_49))) ==> ((v_49 < Unbox_Int(Seq#Index(v_48, LitInt(1)))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_48, LitInt(2)))))));
  assert {:msg "possible division by zero"} (((((v_49 < Unbox_Int(Seq#Index(v_48, LitInt(0)))) && (LitInt(0) < Set#Card(Comp_36(v_49)))) && (v_49 < Unbox_Int(Seq#Index(v_48, LitInt(1))))) && _module.__default.P(Unbox_Int(Seq#Index(v_48, LitInt(2))))) ==> (v_49 != 0));
  assume ((v_49 < Unbox_Int(Seq#Index(v_48, LitInt(0)))) ==> ((LitInt(0) < Set#Card(Comp_37(v_49))) ==> ((v_49 < Unbox_Int(Seq#Index(v_48, LitInt(1)))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_48, LitInt(2)))))));
  res_21 := (((((v_49 < Unbox_Int(Seq#Index(v_48, LitInt(0)))) && (LitInt(0) < Set#Card(Comp_37(v_49)))) && (v_49 < Unbox_Int(Seq#Index(v_48, LitInt(1))))) && _module.__default.P(Unbox_Int(Seq#Index(v_48, LitInt(2))))) && (LitInt(0) < Div(Unbox_Int(Seq#Index(v_48, LitInt(3))), v_49)));
  assume (_module.__default.CompMiddle(v_48, v_49) == res_21);
}

procedure {:verboseName "CompLast (well-formedness)"} CheckWellformed$$_module.__default.CompLast(v_50: Seq, v_51: int)
{
  var res_22: bool;
  assert {:msg "index out of range"} ((0 <= LitInt(0)) && (LitInt(0) < Seq#Length(v_50)));
  assert {:msg "index out of range"} ((v_51 < Unbox_Int(Seq#Index(v_50, LitInt(0)))) ==> ((0 <= LitInt(1)) && (LitInt(1) < Seq#Length(v_50))));
  assert {:msg "index out of range"} (((v_51 < Unbox_Int(Seq#Index(v_50, LitInt(0)))) ==> (v_51 < Unbox_Int(Seq#Index(v_50, LitInt(1))))) ==> ((0 <= LitInt(2)) && (LitInt(2) < Seq#Length(v_50))));
  assert {:msg "function precondition could not be proved"} (((v_51 < Unbox_Int(Seq#Index(v_50, LitInt(0)))) ==> (v_51 < Unbox_Int(Seq#Index(v_50, LitInt(1))))) ==> _module.__default.P#pre(Unbox_Int(Seq#Index(v_50, LitInt(2)))));
  assume (((v_51 < Unbox_Int(Seq#Index(v_50, LitInt(0)))) ==> (v_51 < Unbox_Int(Seq#Index(v_50, LitInt(1))))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_50, LitInt(2)))));
  res_22 := ((((v_51 < Unbox_Int(Seq#Index(v_50, LitInt(0)))) ==> (v_51 < Unbox_Int(Seq#Index(v_50, LitInt(1))))) && _module.__default.P(Unbox_Int(Seq#Index(v_50, LitInt(2))))) && (LitInt(0) < Set#Card(Comp_40(v_51))));
  assume (_module.__default.CompLast(v_50, v_51) == res_22);
}

procedure {:verboseName "MapAndSeqComp (well-formedness)"} CheckWellformed$$_module.__default.MapAndSeqComp(v_52: Seq, v_53: int)
{
  var res_23: bool;
  assert {:msg "index out of range"} ((0 <= LitInt(0)) && (LitInt(0) < Seq#Length(v_52)));
  assert {:msg "element may not be in domain"} ((v_53 < Unbox_Int(Seq#Index(v_52, LitInt(0)))) ==> Map#Domain(Comp_43(v_53))[Box_Int(LitInt(3))]);
  assert {:msg "index out of range"} (((v_53 < Unbox_Int(Seq#Index(v_52, LitInt(0)))) && (LitInt(0) < Unbox_Int(Map#Elements(Comp_44(v_53))[Box_Int(LitInt(3))]))) ==> ((0 <= LitInt(1)) && (LitInt(1) < Seq#Length(v_52))));
  assert {:msg "seq length might be negative"} ((((v_53 < Unbox_Int(Seq#Index(v_52, LitInt(0)))) && (LitInt(0) < Unbox_Int(Map#Elements(Comp_45(v_53))[Box_Int(LitInt(3))]))) && (v_53 < Unbox_Int(Seq#Index(v_52, LitInt(1))))) ==> (0 <= LitInt(5)));
  assert {:msg "function precondition could not be proved"} ((((v_53 < Unbox_Int(Seq#Index(v_52, LitInt(0)))) && (LitInt(0) < Unbox_Int(Map#Elements(Comp_45(v_53))[Box_Int(LitInt(3))]))) && (v_53 < Unbox_Int(Seq#Index(v_52, LitInt(1))))) ==> (forall $seq_i: int :: (((0 <= $seq_i) && ($seq_i < LitInt(5))) ==> Requires#1(LambdaHandle_46(v_53), Box_Int($seq_i)))));
  assert {:msg "index out of range"} ((((v_53 < Unbox_Int(Seq#Index(v_52, LitInt(0)))) && (LitInt(0) < Unbox_Int(Map#Elements(Comp_45(v_53))[Box_Int(LitInt(3))]))) && (v_53 < Unbox_Int(Seq#Index(v_52, LitInt(1))))) ==> ((0 <= LitInt(2)) && (LitInt(2) < Seq#Length(SeqGen_42(LitInt(5), v_53)))));
  assert {:msg "index out of range"} (((((v_53 < Unbox_Int(Seq#Index(v_52, LitInt(0)))) && (LitInt(0) < Unbox_Int(Map#Elements(Comp_47(v_53))[Box_Int(LitInt(3))]))) && (v_53 < Unbox_Int(Seq#Index(v_52, LitInt(1))))) && (LitInt(0) < Unbox_Int(Seq#Index(SeqGen_42(LitInt(5), v_53), LitInt(2))))) ==> ((0 <= LitInt(2)) && (LitInt(2) < Seq#Length(v_52))));
  assert {:msg "function precondition could not be proved"} (((((v_53 < Unbox_Int(Seq#Index(v_52, LitInt(0)))) && (LitInt(0) < Unbox_Int(Map#Elements(Comp_47(v_53))[Box_Int(LitInt(3))]))) && (v_53 < Unbox_Int(Seq#Index(v_52, LitInt(1))))) && (LitInt(0) < Unbox_Int(Seq#Index(SeqGen_42(LitInt(5), v_53), LitInt(2))))) ==> _module.__default.P#pre(Unbox_Int(Seq#Index(v_52, LitInt(2)))));
  assume ((v_53 < Unbox_Int(Seq#Index(v_52, LitInt(0)))) ==> ((LitInt(0) < Unbox_Int(Map#Elements(Comp_49(v_53))[Box_Int(LitInt(3))])) ==> ((v_53 < Unbox_Int(Seq#Index(v_52, LitInt(1)))) ==> ((LitInt(0) < Unbox_Int(Seq#Index(SeqGen_42(LitInt(5), v_53), LitInt(2)))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_52, LitInt(2))))))));
  assert {:msg "index out of range"} ((((((v_53 < Unbox_Int(Seq#Index(v_52, LitInt(0)))) && (LitInt(0) < Unbox_Int(Map#Elements(Comp_49(v_53))[Box_Int(LitInt(3))]))) && (v_53 < Unbox_Int(Seq#Index(v_52, LitInt(1))))) && (LitInt(0) < Unbox_Int(Seq#Index(SeqGen_42(LitInt(5), v_53), LitInt(2))))) && _module.__default.P(Unbox_Int(Seq#Index(v_52, LitInt(2))))) ==> ((0 <= LitInt(3)) && (LitInt(3) < Seq#Length(v_52))));
  assume ((v_53 < Unbox_Int(Seq#Index(v_52, LitInt(0)))) ==> ((LitInt(0) < Unbox_Int(Map#Elements(Comp_49(v_53))[Box_Int(LitInt(3))])) ==> ((v_53 < Unbox_Int(Seq#Index(v_52, LitInt(1)))) ==> ((LitInt(0) < Unbox_Int(Seq#Index(SeqGen_42(LitInt(5), v_53), LitInt(2)))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_52, LitInt(2))))))));
  assert {:msg "possible division by zero"} ((((((v_53 < Unbox_Int(Seq#Index(v_52, LitInt(0)))) && (LitInt(0) < Unbox_Int(Map#Elements(Comp_49(v_53))[Box_Int(LitInt(3))]))) && (v_53 < Unbox_Int(Seq#Index(v_52, LitInt(1))))) && (LitInt(0) < Unbox_Int(Seq#Index(SeqGen_42(LitInt(5), v_53), LitInt(2))))) && _module.__default.P(Unbox_Int(Seq#Index(v_52, LitInt(2))))) ==> (v_53 != 0));
  assume ((v_53 < Unbox_Int(Seq#Index(v_52, LitInt(0)))) ==> ((LitInt(0) < Unbox_Int(Map#Elements(Comp_50(v_53))[Box_Int(LitInt(3))])) ==> ((v_53 < Unbox_Int(Seq#Index(v_52, LitInt(1)))) ==> ((LitInt(0) < Unbox_Int(Seq#Index(SeqGen_42(LitInt(5), v_53), LitInt(2)))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_52, LitInt(2))))))));
  res_23 := ((((((v_53 < Unbox_Int(Seq#Index(v_52, LitInt(0)))) && (LitInt(0) < Unbox_Int(Map#Elements(Comp_50(v_53))[Box_Int(LitInt(3))]))) && (v_53 < Unbox_Int(Seq#Index(v_52, LitInt(1))))) && (LitInt(0) < Unbox_Int(Seq#Index(SeqGen_42(LitInt(5), v_53), LitInt(2))))) && _module.__default.P(Unbox_Int(Seq#Index(v_52, LitInt(2))))) && (LitInt(0) < Div(Unbox_Int(Seq#Index(v_52, LitInt(3))), v_53)));
  assume (_module.__default.MapAndSeqComp(v_52, v_53) == res_23);
}

procedure {:verboseName "LambdaFirst (well-formedness)"} CheckWellformed$$_module.__default.LambdaFirst(v_54: Seq, v_55: int)
{
  var res_24: bool;
  assume Requires#1(LambdaHandle_46(v_55), Box_Int(LitInt(3)));
  assert {:msg "index out of range"} ((LitInt(0) < Unbox_Int(Apply#1(LambdaHandle_46(v_55), Box_Int(LitInt(3))))) ==> ((0 <= LitInt(1)) && (LitInt(1) < Seq#Length(v_54))));
  assume Requires#1(LambdaHandle_46(v_55), Box_Int(LitInt(3)));
  assert {:msg "index out of range"} (((LitInt(0) < Unbox_Int(Apply#1(LambdaHandle_46(v_55), Box_Int(LitInt(3))))) && (v_55 < Unbox_Int(Seq#Index(v_54, LitInt(1))))) ==> ((0 <= LitInt(2)) && (LitInt(2) < Seq#Length(v_54))));
  assume Requires#1(LambdaHandle_46(v_55), Box_Int(LitInt(3)));
  assert {:msg "function precondition could not be proved"} (((LitInt(0) < Unbox_Int(Apply#1(LambdaHandle_46(v_55), Box_Int(LitInt(3))))) && (v_55 < Unbox_Int(Seq#Index(v_54, LitInt(1))))) ==> _module.__default.P#pre(Unbox_Int(Seq#Index(v_54, LitInt(2)))));
  assume (Requires#1(LambdaHandle_46(v_55), Box_Int(LitInt(3))) && ((LitInt(0) < Unbox_Int(Apply#1(LambdaHandle_46(v_55), Box_Int(LitInt(3))))) ==> ((v_55 < Unbox_Int(Seq#Index(v_54, LitInt(1)))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_54, LitInt(2)))))));
  assert {:msg "index out of range"} ((((LitInt(0) < Unbox_Int(Apply#1(LambdaHandle_46(v_55), Box_Int(LitInt(3))))) && (v_55 < Unbox_Int(Seq#Index(v_54, LitInt(1))))) && _module.__default.P(Unbox_Int(Seq#Index(v_54, LitInt(2))))) ==> ((0 <= LitInt(3)) && (LitInt(3) < Seq#Length(v_54))));
  assume (Requires#1(LambdaHandle_46(v_55), Box_Int(LitInt(3))) && ((LitInt(0) < Unbox_Int(Apply#1(LambdaHandle_46(v_55), Box_Int(LitInt(3))))) ==> ((v_55 < Unbox_Int(Seq#Index(v_54, LitInt(1)))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_54, LitInt(2)))))));
  assert {:msg "possible division by zero"} ((((LitInt(0) < Unbox_Int(Apply#1(LambdaHandle_46(v_55), Box_Int(LitInt(3))))) && (v_55 < Unbox_Int(Seq#Index(v_54, LitInt(1))))) && _module.__default.P(Unbox_Int(Seq#Index(v_54, LitInt(2))))) ==> (v_55 != 0));
  assume (Requires#1(LambdaHandle_46(v_55), Box_Int(LitInt(3))) && ((LitInt(0) < Unbox_Int(Apply#1(LambdaHandle_46(v_55), Box_Int(LitInt(3))))) ==> ((v_55 < Unbox_Int(Seq#Index(v_54, LitInt(1)))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_54, LitInt(2)))))));
  res_24 := ((((LitInt(0) < Unbox_Int(Apply#1(LambdaHandle_46(v_55), Box_Int(LitInt(3))))) && (v_55 < Unbox_Int(Seq#Index(v_54, LitInt(1))))) && _module.__default.P(Unbox_Int(Seq#Index(v_54, LitInt(2))))) && (LitInt(0) < Div(Unbox_Int(Seq#Index(v_54, LitInt(3))), v_55)));
  assume (_module.__default.LambdaFirst(v_54, v_55) == res_24);
}

procedure {:verboseName "LambdaMiddle (well-formedness)"} CheckWellformed$$_module.__default.LambdaMiddle(v_56: Seq, v_57: int)
{
  var res_25: bool;
  assert {:msg "index out of range"} ((0 <= LitInt(0)) && (LitInt(0) < Seq#Length(v_56)));
  assume ((v_57 < Unbox_Int(Seq#Index(v_56, LitInt(0)))) ==> Requires#1(LambdaHandle_52(v_57), Box_Int(LitInt(3))));
  assert {:msg "index out of range"} (((v_57 < Unbox_Int(Seq#Index(v_56, LitInt(0)))) && (LitInt(0) < Unbox_Int(Apply#1(LambdaHandle_52(v_57), Box_Int(LitInt(3)))))) ==> ((0 <= LitInt(1)) && (LitInt(1) < Seq#Length(v_56))));
  assume ((v_57 < Unbox_Int(Seq#Index(v_56, LitInt(0)))) ==> Requires#1(LambdaHandle_52(v_57), Box_Int(LitInt(3))));
  assert {:msg "index out of range"} ((((v_57 < Unbox_Int(Seq#Index(v_56, LitInt(0)))) && (LitInt(0) < Unbox_Int(Apply#1(LambdaHandle_52(v_57), Box_Int(LitInt(3)))))) && (v_57 < Unbox_Int(Seq#Index(v_56, LitInt(1))))) ==> ((0 <= LitInt(2)) && (LitInt(2) < Seq#Length(v_56))));
  assume ((v_57 < Unbox_Int(Seq#Index(v_56, LitInt(0)))) ==> Requires#1(LambdaHandle_52(v_57), Box_Int(LitInt(3))));
  assert {:msg "function precondition could not be proved"} ((((v_57 < Unbox_Int(Seq#Index(v_56, LitInt(0)))) && (LitInt(0) < Unbox_Int(Apply#1(LambdaHandle_52(v_57), Box_Int(LitInt(3)))))) && (v_57 < Unbox_Int(Seq#Index(v_56, LitInt(1))))) ==> _module.__default.P#pre(Unbox_Int(Seq#Index(v_56, LitInt(2)))));
  assume ((v_57 < Unbox_Int(Seq#Index(v_56, LitInt(0)))) ==> (Requires#1(LambdaHandle_52(v_57), Box_Int(LitInt(3))) && ((LitInt(0) < Unbox_Int(Apply#1(LambdaHandle_52(v_57), Box_Int(LitInt(3))))) ==> ((v_57 < Unbox_Int(Seq#Index(v_56, LitInt(1)))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_56, LitInt(2))))))));
  assert {:msg "index out of range"} (((((v_57 < Unbox_Int(Seq#Index(v_56, LitInt(0)))) && (LitInt(0) < Unbox_Int(Apply#1(LambdaHandle_52(v_57), Box_Int(LitInt(3)))))) && (v_57 < Unbox_Int(Seq#Index(v_56, LitInt(1))))) && _module.__default.P(Unbox_Int(Seq#Index(v_56, LitInt(2))))) ==> ((0 <= LitInt(3)) && (LitInt(3) < Seq#Length(v_56))));
  assume ((v_57 < Unbox_Int(Seq#Index(v_56, LitInt(0)))) ==> (Requires#1(LambdaHandle_52(v_57), Box_Int(LitInt(3))) && ((LitInt(0) < Unbox_Int(Apply#1(LambdaHandle_52(v_57), Box_Int(LitInt(3))))) ==> ((v_57 < Unbox_Int(Seq#Index(v_56, LitInt(1)))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_56, LitInt(2))))))));
  assert {:msg "possible division by zero"} (((((v_57 < Unbox_Int(Seq#Index(v_56, LitInt(0)))) && (LitInt(0) < Unbox_Int(Apply#1(LambdaHandle_52(v_57), Box_Int(LitInt(3)))))) && (v_57 < Unbox_Int(Seq#Index(v_56, LitInt(1))))) && _module.__default.P(Unbox_Int(Seq#Index(v_56, LitInt(2))))) ==> (v_57 != 0));
  assume ((v_57 < Unbox_Int(Seq#Index(v_56, LitInt(0)))) ==> (Requires#1(LambdaHandle_52(v_57), Box_Int(LitInt(3))) && ((LitInt(0) < Unbox_Int(Apply#1(LambdaHandle_52(v_57), Box_Int(LitInt(3))))) ==> ((v_57 < Unbox_Int(Seq#Index(v_56, LitInt(1)))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_56, LitInt(2))))))));
  res_25 := (((((v_57 < Unbox_Int(Seq#Index(v_56, LitInt(0)))) && (LitInt(0) < Unbox_Int(Apply#1(LambdaHandle_52(v_57), Box_Int(LitInt(3)))))) && (v_57 < Unbox_Int(Seq#Index(v_56, LitInt(1))))) && _module.__default.P(Unbox_Int(Seq#Index(v_56, LitInt(2))))) && (LitInt(0) < Div(Unbox_Int(Seq#Index(v_56, LitInt(3))), v_57)));
  assume (_module.__default.LambdaMiddle(v_56, v_57) == res_25);
}

procedure {:verboseName "LambdaLast (well-formedness)"} CheckWellformed$$_module.__default.LambdaLast(v_58: Seq, v_59: int)
{
  var res_26: bool;
  assert {:msg "index out of range"} ((0 <= LitInt(0)) && (LitInt(0) < Seq#Length(v_58)));
  assert {:msg "index out of range"} (!((v_59 < Unbox_Int(Seq#Index(v_58, LitInt(0))))) ==> ((0 <= LitInt(2)) && (LitInt(2) < Seq#Length(v_58))));
  assert {:msg "function precondition could not be proved"} (!((v_59 < Unbox_Int(Seq#Index(v_58, LitInt(0))))) ==> _module.__default.P#pre(Unbox_Int(Seq#Index(v_58, LitInt(2)))));
  assume (!((v_59 < Unbox_Int(Seq#Index(v_58, LitInt(0))))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_58, LitInt(2)))));
  assert {:msg "index out of range"} (!(((v_59 < Unbox_Int(Seq#Index(v_58, LitInt(0)))) || _module.__default.P(Unbox_Int(Seq#Index(v_58, LitInt(2)))))) ==> ((0 <= LitInt(3)) && (LitInt(3) < Seq#Length(v_58))));
  assume (!((v_59 < Unbox_Int(Seq#Index(v_58, LitInt(0))))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_58, LitInt(2)))));
  assert {:msg "possible division by zero"} (!(((v_59 < Unbox_Int(Seq#Index(v_58, LitInt(0)))) || _module.__default.P(Unbox_Int(Seq#Index(v_58, LitInt(2)))))) ==> (v_59 != 0));
  assume (!((v_59 < Unbox_Int(Seq#Index(v_58, LitInt(0))))) ==> (_module.__default.P#canCall(Unbox_Int(Seq#Index(v_58, LitInt(2)))) && (!(_module.__default.P(Unbox_Int(Seq#Index(v_58, LitInt(2))))) ==> (!((LitInt(0) < Div(Unbox_Int(Seq#Index(v_58, LitInt(3))), v_59))) ==> Requires#1(LambdaHandle_54(v_59), Box_Int(LitInt(3)))))));
  res_26 := ((((v_59 < Unbox_Int(Seq#Index(v_58, LitInt(0)))) || _module.__default.P(Unbox_Int(Seq#Index(v_58, LitInt(2))))) || (LitInt(0) < Div(Unbox_Int(Seq#Index(v_58, LitInt(3))), v_59))) || (LitInt(0) < Unbox_Int(Apply#1(LambdaHandle_54(v_59), Box_Int(LitInt(3))))));
  assume (_module.__default.LambdaLast(v_58, v_59) == res_26);
}

procedure {:verboseName "FunctionValue (well-formedness)"} CheckWellformed$$_module.__default.FunctionValue(v_60: HandleType, v_61: Seq, v_62: int)
{
  var res_27: bool;
  assume (forall $arg_0: Box :: { Requires#1(v_60, $arg_0) } Requires#1(v_60, $arg_0));
  assert {:msg "index out of range"} ((0 <= LitInt(0)) && (LitInt(0) < Seq#Length(v_61)));
  assert {:msg "index out of range"} (((v_62 < Unbox_Int(Seq#Index(v_61, LitInt(0)))) && (v_60 == FnHandle_56)) ==> ((0 <= LitInt(1)) && (LitInt(1) < Seq#Length(v_61))));
  assume ((v_62 < Unbox_Int(Seq#Index(v_61, LitInt(0)))) ==> ((v_60 == FnHandle_56) ==> Requires#1(v_60, Box_Int(Unbox_Int(Seq#Index(v_61, LitInt(1)))))));
  assert {:msg "index out of range"} ((((v_62 < Unbox_Int(Seq#Index(v_61, LitInt(0)))) && (v_60 == FnHandle_56)) && Unbox_Bool(Apply#1(v_60, Box_Int(Unbox_Int(Seq#Index(v_61, LitInt(1))))))) ==> ((0 <= LitInt(2)) && (LitInt(2) < Seq#Length(v_61))));
  assume ((v_62 < Unbox_Int(Seq#Index(v_61, LitInt(0)))) ==> ((v_60 == FnHandle_56) ==> Requires#1(v_60, Box_Int(Unbox_Int(Seq#Index(v_61, LitInt(1)))))));
  assert {:msg "function precondition could not be proved"} ((((v_62 < Unbox_Int(Seq#Index(v_61, LitInt(0)))) && (v_60 == FnHandle_56)) && Unbox_Bool(Apply#1(v_60, Box_Int(Unbox_Int(Seq#Index(v_61, LitInt(1))))))) ==> _module.__default.P#pre(Unbox_Int(Seq#Index(v_61, LitInt(2)))));
  assume ((v_62 < Unbox_Int(Seq#Index(v_61, LitInt(0)))) ==> ((v_60 == FnHandle_56) ==> (Requires#1(v_60, Box_Int(Unbox_Int(Seq#Index(v_61, LitInt(1))))) && (Unbox_Bool(Apply#1(v_60, Box_Int(Unbox_Int(Seq#Index(v_61, LitInt(1)))))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_61, LitInt(2))))))));
  assert {:msg "index out of range"} (((((v_62 < Unbox_Int(Seq#Index(v_61, LitInt(0)))) && (v_60 == FnHandle_56)) && Unbox_Bool(Apply#1(v_60, Box_Int(Unbox_Int(Seq#Index(v_61, LitInt(1))))))) && _module.__default.P(Unbox_Int(Seq#Index(v_61, LitInt(2))))) ==> ((0 <= LitInt(3)) && (LitInt(3) < Seq#Length(v_61))));
  assume ((v_62 < Unbox_Int(Seq#Index(v_61, LitInt(0)))) ==> ((v_60 == FnHandle_56) ==> (Requires#1(v_60, Box_Int(Unbox_Int(Seq#Index(v_61, LitInt(1))))) && (Unbox_Bool(Apply#1(v_60, Box_Int(Unbox_Int(Seq#Index(v_61, LitInt(1)))))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_61, LitInt(2))))))));
  assert {:msg "possible division by zero"} (((((v_62 < Unbox_Int(Seq#Index(v_61, LitInt(0)))) && (v_60 == FnHandle_56)) && Unbox_Bool(Apply#1(v_60, Box_Int(Unbox_Int(Seq#Index(v_61, LitInt(1))))))) && _module.__default.P(Unbox_Int(Seq#Index(v_61, LitInt(2))))) ==> (v_62 != 0));
  assume ((v_62 < Unbox_Int(Seq#Index(v_61, LitInt(0)))) ==> ((v_60 == FnHandle_56) ==> (Requires#1(v_60, Box_Int(Unbox_Int(Seq#Index(v_61, LitInt(1))))) && (Unbox_Bool(Apply#1(v_60, Box_Int(Unbox_Int(Seq#Index(v_61, LitInt(1)))))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_61, LitInt(2))))))));
  res_27 := (((((v_62 < Unbox_Int(Seq#Index(v_61, LitInt(0)))) && (v_60 == FnHandle_56)) && Unbox_Bool(Apply#1(v_60, Box_Int(Unbox_Int(Seq#Index(v_61, LitInt(1))))))) && _module.__default.P(Unbox_Int(Seq#Index(v_61, LitInt(2))))) && (LitInt(0) < Div(Unbox_Int(Seq#Index(v_61, LitInt(3))), v_62)));
  assume (_module.__default.FunctionValue(v_60, v_61, v_62) == res_27);
}

procedure {:verboseName "StringFirst (well-formedness)"} CheckWellformed$$_module.__default.StringFirst(v_63: Seq, v_64: Seq, v_65: int)
{
  var res_28: bool;
  assert {:msg "index out of range"} (Seq#Equal(v_63, LitSeq($StrLit#0)) ==> ((0 <= LitInt(1)) && (LitInt(1) < Seq#Length(v_64))));
  assert {:msg "index out of range"} ((Seq#Equal(v_63, LitSeq($StrLit#0)) && (v_65 < Unbox_Int(Seq#Index(v_64, LitInt(1))))) ==> ((0 <= LitInt(2)) && (LitInt(2) < Seq#Length(v_64))));
  assert {:msg "function precondition could not be proved"} ((Seq#Equal(v_63, LitSeq($StrLit#0)) && (v_65 < Unbox_Int(Seq#Index(v_64, LitInt(1))))) ==> _module.__default.P#pre(Unbox_Int(Seq#Index(v_64, LitInt(2)))));
  assume (Seq#Equal(v_63, LitSeq($StrLit#0)) ==> ((v_65 < Unbox_Int(Seq#Index(v_64, LitInt(1)))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_64, LitInt(2))))));
  assert {:msg "index out of range"} (((Seq#Equal(v_63, LitSeq($StrLit#0)) && (v_65 < Unbox_Int(Seq#Index(v_64, LitInt(1))))) && _module.__default.P(Unbox_Int(Seq#Index(v_64, LitInt(2))))) ==> ((0 <= LitInt(3)) && (LitInt(3) < Seq#Length(v_64))));
  assume (Seq#Equal(v_63, LitSeq($StrLit#0)) ==> ((v_65 < Unbox_Int(Seq#Index(v_64, LitInt(1)))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_64, LitInt(2))))));
  assert {:msg "possible division by zero"} (((Seq#Equal(v_63, LitSeq($StrLit#0)) && (v_65 < Unbox_Int(Seq#Index(v_64, LitInt(1))))) && _module.__default.P(Unbox_Int(Seq#Index(v_64, LitInt(2))))) ==> (v_65 != 0));
  assume (Seq#Equal(v_63, LitSeq($StrLit#0)) ==> ((v_65 < Unbox_Int(Seq#Index(v_64, LitInt(1)))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_64, LitInt(2))))));
  res_28 := (((Seq#Equal(v_63, LitSeq($StrLit#0)) && (v_65 < Unbox_Int(Seq#Index(v_64, LitInt(1))))) && _module.__default.P(Unbox_Int(Seq#Index(v_64, LitInt(2))))) && (LitInt(0) < Div(Unbox_Int(Seq#Index(v_64, LitInt(3))), v_65)));
  assume (_module.__default.StringFirst(v_63, v_64, v_65) == res_28);
}

procedure {:verboseName "StringMiddle (well-formedness)"} CheckWellformed$$_module.__default.StringMiddle(v_66: Seq, v_67: Seq, v_68: int)
{
  var res_29: bool;
  assert {:msg "index out of range"} ((0 <= LitInt(0)) && (LitInt(0) < Seq#Length(v_67)));
  assert {:msg "index out of range"} (((v_68 < Unbox_Int(Seq#Index(v_67, LitInt(0)))) && !(Seq#Equal(v_66, LitSeq($StrLit#1)))) ==> ((0 <= LitInt(1)) && (LitInt(1) < Seq#Length(v_67))));
  assert {:msg "index out of range"} (((((v_68 < Unbox_Int(Seq#Index(v_67, LitInt(0)))) && !(Seq#Equal(v_66, LitSeq($StrLit#1)))) && (v_68 < Unbox_Int(Seq#Index(v_67, LitInt(1))))) && !(Seq#Equal(v_67, LitSeq($SeqLit#0)))) ==> ((0 <= LitInt(2)) && (LitInt(2) < Seq#Length(v_67))));
  assert {:msg "function precondition could not be proved"} (((((v_68 < Unbox_Int(Seq#Index(v_67, LitInt(0)))) && !(Seq#Equal(v_66, LitSeq($StrLit#1)))) && (v_68 < Unbox_Int(Seq#Index(v_67, LitInt(1))))) && !(Seq#Equal(v_67, LitSeq($SeqLit#0)))) ==> _module.__default.P#pre(Unbox_Int(Seq#Index(v_67, LitInt(2)))));
  assume ((v_68 < Unbox_Int(Seq#Index(v_67, LitInt(0)))) ==> (!(Seq#Equal(v_66, LitSeq($StrLit#1))) ==> ((v_68 < Unbox_Int(Seq#Index(v_67, LitInt(1)))) ==> (!(Seq#Equal(v_67, LitSeq($SeqLit#0))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_67, LitInt(2))))))));
  assert {:msg "index out of range"} ((((((v_68 < Unbox_Int(Seq#Index(v_67, LitInt(0)))) && !(Seq#Equal(v_66, LitSeq($StrLit#1)))) && (v_68 < Unbox_Int(Seq#Index(v_67, LitInt(1))))) && !(Seq#Equal(v_67, LitSeq($SeqLit#0)))) && _module.__default.P(Unbox_Int(Seq#Index(v_67, LitInt(2))))) ==> ((0 <= LitInt(3)) && (LitInt(3) < Seq#Length(v_67))));
  assume ((v_68 < Unbox_Int(Seq#Index(v_67, LitInt(0)))) ==> (!(Seq#Equal(v_66, LitSeq($StrLit#1))) ==> ((v_68 < Unbox_Int(Seq#Index(v_67, LitInt(1)))) ==> (!(Seq#Equal(v_67, LitSeq($SeqLit#0))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_67, LitInt(2))))))));
  assert {:msg "possible division by zero"} ((((((v_68 < Unbox_Int(Seq#Index(v_67, LitInt(0)))) && !(Seq#Equal(v_66, LitSeq($StrLit#1)))) && (v_68 < Unbox_Int(Seq#Index(v_67, LitInt(1))))) && !(Seq#Equal(v_67, LitSeq($SeqLit#0)))) && _module.__default.P(Unbox_Int(Seq#Index(v_67, LitInt(2))))) ==> (v_68 != 0));
  assume ((v_68 < Unbox_Int(Seq#Index(v_67, LitInt(0)))) ==> (!(Seq#Equal(v_66, LitSeq($StrLit#1))) ==> ((v_68 < Unbox_Int(Seq#Index(v_67, LitInt(1)))) ==> (!(Seq#Equal(v_67, LitSeq($SeqLit#0))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_67, LitInt(2))))))));
  res_29 := ((((((v_68 < Unbox_Int(Seq#Index(v_67, LitInt(0)))) && !(Seq#Equal(v_66, LitSeq($StrLit#1)))) && (v_68 < Unbox_Int(Seq#Index(v_67, LitInt(1))))) && !(Seq#Equal(v_67, LitSeq($SeqLit#0)))) && _module.__default.P(Unbox_Int(Seq#Index(v_67, LitInt(2))))) && (LitInt(0) < Div(Unbox_Int(Seq#Index(v_67, LitInt(3))), v_68)));
  assume (_module.__default.StringMiddle(v_66, v_67, v_68) == res_29);
}

procedure {:verboseName "StringLast (well-formedness)"} CheckWellformed$$_module.__default.StringLast(v_69: Seq, v_70: Seq, v_71: int)
{
  var res_30: bool;
  assert {:msg "index out of range"} ((0 <= LitInt(0)) && (LitInt(0) < Seq#Length(v_70)));
  assert {:msg "index out of range"} ((v_71 < Unbox_Int(Seq#Index(v_70, LitInt(0)))) ==> ((0 <= LitInt(2)) && (LitInt(2) < Seq#Length(v_70))));
  assert {:msg "function precondition could not be proved"} ((v_71 < Unbox_Int(Seq#Index(v_70, LitInt(0)))) ==> _module.__default.P#pre(Unbox_Int(Seq#Index(v_70, LitInt(2)))));
  assume ((v_71 < Unbox_Int(Seq#Index(v_70, LitInt(0)))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_70, LitInt(2)))));
  assert {:msg "index out of range"} (((v_71 < Unbox_Int(Seq#Index(v_70, LitInt(0)))) && _module.__default.P(Unbox_Int(Seq#Index(v_70, LitInt(2))))) ==> ((0 <= LitInt(3)) && (LitInt(3) < Seq#Length(v_70))));
  assume ((v_71 < Unbox_Int(Seq#Index(v_70, LitInt(0)))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_70, LitInt(2)))));
  assert {:msg "possible division by zero"} (((v_71 < Unbox_Int(Seq#Index(v_70, LitInt(0)))) && _module.__default.P(Unbox_Int(Seq#Index(v_70, LitInt(2))))) ==> (v_71 != 0));
  assume ((v_71 < Unbox_Int(Seq#Index(v_70, LitInt(0)))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_70, LitInt(2)))));
  res_30 := ((((v_71 < Unbox_Int(Seq#Index(v_70, LitInt(0)))) && _module.__default.P(Unbox_Int(Seq#Index(v_70, LitInt(2))))) && (LitInt(0) < Div(Unbox_Int(Seq#Index(v_70, LitInt(3))), v_71))) && Seq#Equal(v_69, LitSeq($StrLit#2)));
  assume (_module.__default.StringLast(v_69, v_70, v_71) == res_30);
}

procedure {:verboseName "StatementExpr (well-formedness)"} CheckWellformed$$_module.__default.StatementExpr(v_72: Seq, v_73: int)
{
  var res_31: bool;
  assert {:msg "index out of range"} ((0 <= LitInt(0)) && (LitInt(0) < Seq#Length(v_72)));
  assert {:msg "index out of range"} ((v_73 < Unbox_Int(Seq#Index(v_72, LitInt(0)))) ==> ((0 <= LitInt(1)) && (LitInt(1) < Seq#Length(v_72))));
  assert {:msg "assertion might not hold"} ((v_73 < Unbox_Int(Seq#Index(v_72, LitInt(0)))) ==> (LitInt(0) < Unbox_Int(Seq#Index(v_72, LitInt(1)))));
  assume ((v_73 < Unbox_Int(Seq#Index(v_72, LitInt(0)))) ==> (LitInt(0) < Unbox_Int(Seq#Index(v_72, LitInt(1)))));
  assert {:msg "index out of range"} ((v_73 < Unbox_Int(Seq#Index(v_72, LitInt(0)))) ==> ((0 <= LitInt(1)) && (LitInt(1) < Seq#Length(v_72))));
  assert {:msg "index out of range"} (((v_73 < Unbox_Int(Seq#Index(v_72, LitInt(0)))) && (v_73 < Unbox_Int(Seq#Index(v_72, LitInt(1))))) ==> ((0 <= LitInt(2)) && (LitInt(2) < Seq#Length(v_72))));
  assert {:msg "function precondition could not be proved"} (((v_73 < Unbox_Int(Seq#Index(v_72, LitInt(0)))) && (v_73 < Unbox_Int(Seq#Index(v_72, LitInt(1))))) ==> _module.__default.P#pre(Unbox_Int(Seq#Index(v_72, LitInt(2)))));
  assume ((v_73 < Unbox_Int(Seq#Index(v_72, LitInt(0)))) ==> ((v_73 < Unbox_Int(Seq#Index(v_72, LitInt(1)))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_72, LitInt(2))))));
  assert {:msg "index out of range"} ((((v_73 < Unbox_Int(Seq#Index(v_72, LitInt(0)))) && (v_73 < Unbox_Int(Seq#Index(v_72, LitInt(1))))) && _module.__default.P(Unbox_Int(Seq#Index(v_72, LitInt(2))))) ==> ((0 <= LitInt(3)) && (LitInt(3) < Seq#Length(v_72))));
  assume ((v_73 < Unbox_Int(Seq#Index(v_72, LitInt(0)))) ==> ((v_73 < Unbox_Int(Seq#Index(v_72, LitInt(1)))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_72, LitInt(2))))));
  assert {:msg "possible division by zero"} ((((v_73 < Unbox_Int(Seq#Index(v_72, LitInt(0)))) && (v_73 < Unbox_Int(Seq#Index(v_72, LitInt(1))))) && _module.__default.P(Unbox_Int(Seq#Index(v_72, LitInt(2))))) ==> (v_73 != 0));
  assume ((v_73 < Unbox_Int(Seq#Index(v_72, LitInt(0)))) ==> ((v_73 < Unbox_Int(Seq#Index(v_72, LitInt(1)))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_72, LitInt(2))))));
  res_31 := ((((v_73 < Unbox_Int(Seq#Index(v_72, LitInt(0)))) && (v_73 < Unbox_Int(Seq#Index(v_72, LitInt(1))))) && _module.__default.P(Unbox_Int(Seq#Index(v_72, LitInt(2))))) && (LitInt(0) < Div(Unbox_Int(Seq#Index(v_72, LitInt(3))), v_73)));
  assume (_module.__default.StatementExpr(v_72, v_73) == res_31);
}

procedure {:verboseName "Heap (well-formedness)"} CheckWellformed$$_module.__default.Heap($Heap: Heap, v_74: ref, v_75: ref, v_76: Seq, v_77: int)
{
  var res_32: bool;
  assume $IsGoodHeap($Heap);
  assume $IsHeapAnchor($Heap);
  assume ((v_74 != null) && (dtype(v_74) == 1));
  assume ((v_74 == null) || Unbox_Bool(read($Heap, v_74, alloc)));
  assume ((v_75 != null) ==> (dtype(v_75) == 1));
  assume ((v_75 == null) || Unbox_Bool(read($Heap, v_75, alloc)));
  assert {:msg "target object might be null"} (!((v_75 == null)) ==> (v_75 != null));
  assert {:msg "insufficient reads clause to read field"} (!((v_75 == null)) ==> ((v_75 == v_74) || (v_75 == v_75)));
  assert {:msg "target object might be null"} ((!((v_75 == null)) && (v_77 < Unbox_Int(read($Heap, v_75, _module.Cell.data)))) ==> (v_74 != null));
  assert {:msg "insufficient reads clause to read field"} ((!((v_75 == null)) && (v_77 < Unbox_Int(read($Heap, v_75, _module.Cell.data)))) ==> ((v_74 == v_74) || (v_74 == v_75)));
  assert {:msg "target object might be null"} ((!((v_75 == null)) && (v_77 < Unbox_Int(read($Heap, v_75, _module.Cell.data)))) ==> (v_75 != null));
  assert {:msg "insufficient reads clause to read field"} ((!((v_75 == null)) && (v_77 < Unbox_Int(read($Heap, v_75, _module.Cell.data)))) ==> ((v_75 == v_74) || (v_75 == v_75)));
  assert {:msg "possible division by zero"} ((!((v_75 == null)) && (v_77 < Unbox_Int(read($Heap, v_75, _module.Cell.data)))) ==> (Unbox_Int(read($Heap, v_75, _module.Cell.data)) != 0));
  assert {:msg "index out of range"} (((!((v_75 == null)) && (v_77 < Unbox_Int(read($Heap, v_75, _module.Cell.data)))) && (LitInt(0) < Div(Unbox_Int(read($Heap, v_74, _module.Cell.data)), Unbox_Int(read($Heap, v_75, _module.Cell.data))))) ==> ((0 <= LitInt(2)) && (LitInt(2) < Seq#Length(v_76))));
  assert {:msg "function precondition could not be proved"} (((!((v_75 == null)) && (v_77 < Unbox_Int(read($Heap, v_75, _module.Cell.data)))) && (LitInt(0) < Div(Unbox_Int(read($Heap, v_74, _module.Cell.data)), Unbox_Int(read($Heap, v_75, _module.Cell.data))))) ==> _module.__default.P#pre(Unbox_Int(Seq#Index(v_76, LitInt(2)))));
  assume (!((v_75 == null)) ==> ((v_77 < Unbox_Int(read($Heap, v_75, _module.Cell.data))) ==> ((LitInt(0) < Div(Unbox_Int(read($Heap, v_74, _module.Cell.data)), Unbox_Int(read($Heap, v_75, _module.Cell.data)))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_76, LitInt(2)))))));
  assert {:msg "index out of range"} ((((!((v_75 == null)) && (v_77 < Unbox_Int(read($Heap, v_75, _module.Cell.data)))) && (LitInt(0) < Div(Unbox_Int(read($Heap, v_74, _module.Cell.data)), Unbox_Int(read($Heap, v_75, _module.Cell.data))))) && _module.__default.P(Unbox_Int(Seq#Index(v_76, LitInt(2))))) ==> ((0 <= LitInt(3)) && (LitInt(3) < Seq#Length(v_76))));
  assume (!((v_75 == null)) ==> ((v_77 < Unbox_Int(read($Heap, v_75, _module.Cell.data))) ==> ((LitInt(0) < Div(Unbox_Int(read($Heap, v_74, _module.Cell.data)), Unbox_Int(read($Heap, v_75, _module.Cell.data)))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_76, LitInt(2)))))));
  assert {:msg "possible division by zero"} ((((!((v_75 == null)) && (v_77 < Unbox_Int(read($Heap, v_75, _module.Cell.data)))) && (LitInt(0) < Div(Unbox_Int(read($Heap, v_74, _module.Cell.data)), Unbox_Int(read($Heap, v_75, _module.Cell.data))))) && _module.__default.P(Unbox_Int(Seq#Index(v_76, LitInt(2))))) ==> (v_77 != 0));
  assume (!((v_75 == null)) ==> ((v_77 < Unbox_Int(read($Heap, v_75, _module.Cell.data))) ==> ((LitInt(0) < Div(Unbox_Int(read($Heap, v_74, _module.Cell.data)), Unbox_Int(read($Heap, v_75, _module.Cell.data)))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_76, LitInt(2)))))));
  res_32 := ((((!((v_75 == null)) && (v_77 < Unbox_Int(read($Heap, v_75, _module.Cell.data)))) && (LitInt(0) < Div(Unbox_Int(read($Heap, v_74, _module.Cell.data)), Unbox_Int(read($Heap, v_75, _module.Cell.data))))) && _module.__default.P(Unbox_Int(Seq#Index(v_76, LitInt(2))))) && (LitInt(0) < Div(Unbox_Int(Seq#Index(v_76, LitInt(3))), v_77)));
  assume (_module.__default.Heap($Heap, v_74, v_75, v_76, v_77) == res_32);
}

procedure {:verboseName "TwoState (well-formedness)"} CheckWellformed$$_module.__default.TwoState($Heap_old: Heap, $Heap: Heap, v_78: ref, v_79: Seq, v_80: int)
{
  var res_33: bool;
  assume $IsGoodHeap($Heap_old);
  assume $IsGoodHeap($Heap);
  assume $HeapSucc($Heap_old, $Heap);
  assume $IsHeapAnchor($Heap);
  assume ((v_78 != null) && (dtype(v_78) == 1));
  assume ((v_78 == null) || Unbox_Bool(read($Heap, v_78, alloc)));
  assume ((v_78 == null) || Unbox_Bool(read($Heap_old, v_78, alloc)));
  assert {:msg "target object might be null"} (v_78 != null);
  assert {:msg "target object might not be allocated in the old state"} ((v_78 == null) || Unbox_Bool(read($Heap_old, v_78, alloc)));
  assert {:msg "target object might be null"} ((v_80 < Unbox_Int(read($Heap_old, v_78, _module.Cell.data))) ==> (v_78 != null));
  assert {:msg "insufficient reads clause to read field"} ((v_80 < Unbox_Int(read($Heap_old, v_78, _module.Cell.data))) ==> (v_78 == v_78));
  assert {:msg "target object might be null"} ((v_80 < Unbox_Int(read($Heap_old, v_78, _module.Cell.data))) ==> (v_78 != null));
  assert {:msg "target object might not be allocated in the old state"} ((v_80 < Unbox_Int(read($Heap_old, v_78, _module.Cell.data))) ==> ((v_78 == null) || Unbox_Bool(read($Heap_old, v_78, alloc))));
  assert {:msg "possible division by zero"} ((v_80 < Unbox_Int(read($Heap_old, v_78, _module.Cell.data))) ==> (Unbox_Int(read($Heap_old, v_78, _module.Cell.data)) != 0));
  assert {:msg "index out of range"} (((v_80 < Unbox_Int(read($Heap_old, v_78, _module.Cell.data))) && (LitInt(0) < Div(Unbox_Int(read($Heap, v_78, _module.Cell.data)), Unbox_Int(read($Heap_old, v_78, _module.Cell.data))))) ==> ((0 <= LitInt(2)) && (LitInt(2) < Seq#Length(v_79))));
  assert {:msg "function precondition could not be proved"} (((v_80 < Unbox_Int(read($Heap_old, v_78, _module.Cell.data))) && (LitInt(0) < Div(Unbox_Int(read($Heap, v_78, _module.Cell.data)), Unbox_Int(read($Heap_old, v_78, _module.Cell.data))))) ==> _module.__default.P#pre(Unbox_Int(Seq#Index(v_79, LitInt(2)))));
  assume ((v_80 < Unbox_Int(read($Heap_old, v_78, _module.Cell.data))) ==> ((LitInt(0) < Div(Unbox_Int(read($Heap, v_78, _module.Cell.data)), Unbox_Int(read($Heap_old, v_78, _module.Cell.data)))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_79, LitInt(2))))));
  assert {:msg "index out of range"} ((((v_80 < Unbox_Int(read($Heap_old, v_78, _module.Cell.data))) && (LitInt(0) < Div(Unbox_Int(read($Heap, v_78, _module.Cell.data)), Unbox_Int(read($Heap_old, v_78, _module.Cell.data))))) && _module.__default.P(Unbox_Int(Seq#Index(v_79, LitInt(2))))) ==> ((0 <= LitInt(3)) && (LitInt(3) < Seq#Length(v_79))));
  assume ((v_80 < Unbox_Int(read($Heap_old, v_78, _module.Cell.data))) ==> ((LitInt(0) < Div(Unbox_Int(read($Heap, v_78, _module.Cell.data)), Unbox_Int(read($Heap_old, v_78, _module.Cell.data)))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_79, LitInt(2))))));
  assert {:msg "possible division by zero"} ((((v_80 < Unbox_Int(read($Heap_old, v_78, _module.Cell.data))) && (LitInt(0) < Div(Unbox_Int(read($Heap, v_78, _module.Cell.data)), Unbox_Int(read($Heap_old, v_78, _module.Cell.data))))) && _module.__default.P(Unbox_Int(Seq#Index(v_79, LitInt(2))))) ==> (v_80 != 0));
  assume ((v_80 < Unbox_Int(read($Heap_old, v_78, _module.Cell.data))) ==> ((LitInt(0) < Div(Unbox_Int(read($Heap, v_78, _module.Cell.data)), Unbox_Int(read($Heap_old, v_78, _module.Cell.data)))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_79, LitInt(2))))));
  res_33 := ((((v_80 < Unbox_Int(read($Heap_old, v_78, _module.Cell.data))) && (LitInt(0) < Div(Unbox_Int(read($Heap, v_78, _module.Cell.data)), Unbox_Int(read($Heap_old, v_78, _module.Cell.data))))) && _module.__default.P(Unbox_Int(Seq#Index(v_79, LitInt(2))))) && (LitInt(0) < Div(Unbox_Int(Seq#Index(v_79, LitInt(3))), v_80)));
  assume (_module.__default.TwoState($Heap_old, $Heap, v_78, v_79, v_80) == res_33);
}

procedure {:verboseName "BitVectors (well-formedness)"} CheckWellformed$$_module.__default.BitVectors(v_81: bv8, v_82: bv8, v_83: int, v_84: Seq)
{
  var res_34: bool;
  assume (v_83 == 0);
  assert {:msg "possible division by zero"} (v_82 != 0bv8);
  assert {:msg "when converting shift amount to a bit vector, the value to be converted might not fit in bv4"} ((bvugt(bvudiv(v_81, v_82), 1bv8) && (bvand(v_81, v_82) == 0bv8)) ==> ((0 <= LitInt(1)) && (LitInt(1) < 16)));
  assert {:msg "shift amount must not exceed the width of the result (8)"} ((bvugt(bvudiv(v_81, v_82), 1bv8) && (bvand(v_81, v_82) == 0bv8)) ==> (LitInt(1) <= 8));
  assert {:msg "rotate amount must be non-negative"} (((bvugt(bvudiv(v_81, v_82), 1bv8) && (bvand(v_81, v_82) == 0bv8)) && !((bvshl(v_81, 1bv8) == v_82))) ==> (0 <= LitInt(2)));
  assert {:msg "rotate amount must not exceed the width of the result (8)"} (((bvugt(bvudiv(v_81, v_82), 1bv8) && (bvand(v_81, v_82) == 0bv8)) && !((bvshl(v_81, 1bv8) == v_82))) ==> (LitInt(2) <= 8));
  assert {:msg "index out of range"} ((((((bvugt(bvudiv(v_81, v_82), 1bv8) && (bvand(v_81, v_82) == 0bv8)) && !((bvshl(v_81, 1bv8) == v_82))) && bvuge(bvor(bvshl(v_81, 2bv8), bvlshr(v_81, bvsub(8bv8, 2bv8))), v_82)) && (v_83 == v_83)) && (LitInt(0) <= v_83)) ==> ((0 <= LitInt(0)) && (LitInt(0) < Seq#Length(v_84))));
  assert {:msg "index out of range"} (((((((bvugt(bvudiv(v_81, v_82), 1bv8) && (bvand(v_81, v_82) == 0bv8)) && !((bvshl(v_81, 1bv8) == v_82))) && bvuge(bvor(bvshl(v_81, 2bv8), bvlshr(v_81, bvsub(8bv8, 2bv8))), v_82)) && (v_83 == v_83)) && (LitInt(0) <= v_83)) && (LitInt(0) < Unbox_Int(Seq#Index(v_84, LitInt(0))))) ==> ((0 <= LitInt(1)) && (LitInt(1) < Seq#Length(v_84))));
  assert {:msg "function precondition could not be proved"} (((((((bvugt(bvudiv(v_81, v_82), 1bv8) && (bvand(v_81, v_82) == 0bv8)) && !((bvshl(v_81, 1bv8) == v_82))) && bvuge(bvor(bvshl(v_81, 2bv8), bvlshr(v_81, bvsub(8bv8, 2bv8))), v_82)) && (v_83 == v_83)) && (LitInt(0) <= v_83)) && (LitInt(0) < Unbox_Int(Seq#Index(v_84, LitInt(0))))) ==> _module.__default.P#pre(Unbox_Int(Seq#Index(v_84, LitInt(1)))));
  assume (bvugt(bvudiv(v_81, v_82), 1bv8) ==> ((bvand(v_81, v_82) == 0bv8) ==> (!((bvshl(v_81, 1bv8) == v_82)) ==> (bvuge(bvor(bvshl(v_81, 2bv8), bvlshr(v_81, bvsub(8bv8, 2bv8))), v_82) ==> ((v_83 == v_83) ==> ((LitInt(0) <= v_83) ==> ((LitInt(0) < Unbox_Int(Seq#Index(v_84, LitInt(0)))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_84, LitInt(1)))))))))));
  res_34 := (((((((bvugt(bvudiv(v_81, v_82), 1bv8) && (bvand(v_81, v_82) == 0bv8)) && !((bvshl(v_81, 1bv8) == v_82))) && bvuge(bvor(bvshl(v_81, 2bv8), bvlshr(v_81, bvsub(8bv8, 2bv8))), v_82)) && (v_83 == v_83)) && (LitInt(0) <= v_83)) && (LitInt(0) < Unbox_Int(Seq#Index(v_84, LitInt(0))))) && _module.__default.P(Unbox_Int(Seq#Index(v_84, LitInt(1)))));
  assume (_module.__default.BitVectors(v_81, v_82, v_83, v_84) == res_34);
}

procedure {:verboseName "Relations (well-formedness)"} CheckWellformed$$_module.__default.Relations(v_85: DatatypeType, v_86: DatatypeType, v_87: [Box]bool, v_88: [Box]bool, v_89: Map, v_90: real, v_91: Seq)
{
  var res_35: bool;
  assume $Is__module.Color(v_85);
  assume $Is__module.Color(v_86);
  assume (forall $bx: Box :: { v_87[$bx] } (v_87[$bx] ==> (Box_Int(Unbox_Int($bx)) == $bx)));
  assume (forall $bx: Box :: { v_88[$bx] } (v_88[$bx] ==> (Box_Int(Unbox_Int($bx)) == $bx)));
  assume $IsMap(v_89);
  assume (forall $bx: Box :: { Map#Domain(v_89)[$bx] } (Map#Domain(v_89)[$bx] ==> (Box_Int(Unbox_Int($bx)) == $bx)));
  assert {:msg "destructor 'v' can only be applied to datatype values constructed by Blue"} ((!((v_85 == v_86)) && is#_module.Color.Blue(v_85)) ==> is#_module.Color.Blue(v_85));
  assert {:msg "element may not be in domain"} ((((((((!((v_85 == v_86)) && is#_module.Color.Blue(v_85)) && (LitInt(0) < _module.Color.v(v_85))) && Set#Subset(v_87, v_88)) && Set#Disjoint(v_87, v_88)) && v_87[Box_Int(LitInt(3))]) && !(Map#Domain(v_89)[Box_Int(LitInt(4))])) && (Set#Subset(v_87, Set#Union(v_87, v_88)) && !(Set#Equal(v_87, Set#Union(v_87, v_88))))) ==> Map#Domain(v_89)[Box_Int(LitInt(3))]);
  assert {:msg "possible division by zero"} (((((((((!((v_85 == v_86)) && is#_module.Color.Blue(v_85)) && (LitInt(0) < _module.Color.v(v_85))) && Set#Subset(v_87, v_88)) && Set#Disjoint(v_87, v_88)) && v_87[Box_Int(LitInt(3))]) && !(Map#Domain(v_89)[Box_Int(LitInt(4))])) && (Set#Subset(v_87, Set#Union(v_87, v_88)) && !(Set#Equal(v_87, Set#Union(v_87, v_88))))) && (LitInt(0) < Unbox_Int(Map#Elements(v_89)[Box_Int(LitInt(3))]))) ==> (v_90 != 0.0));
  assert {:msg "lower bound out of range"} (((((((((((((!((v_85 == v_86)) && is#_module.Color.Blue(v_85)) && (LitInt(0) < _module.Color.v(v_85))) && Set#Subset(v_87, v_88)) && Set#Disjoint(v_87, v_88)) && v_87[Box_Int(LitInt(3))]) && !(Map#Domain(v_89)[Box_Int(LitInt(4))])) && (Set#Subset(v_87, Set#Union(v_87, v_88)) && !(Set#Equal(v_87, Set#Union(v_87, v_88))))) && (LitInt(0) < Unbox_Int(Map#Elements(v_89)[Box_Int(LitInt(3))]))) && (1.0 <= (v_90 / v_90))) && ((Seq#Length(v_91) <= Seq#Length(Seq#Append(v_91, v_91))) && Seq#SameUntil(v_91, Seq#Append(v_91, v_91), Seq#Length(v_91)))) && (char#ToInt(LitChar(char#FromInt(97))) < char#ToInt(LitChar(char#FromInt(98))))) && ((v_85 == v_86) <==> Set#Equal(v_87, v_88))) ==> ((0 <= LitInt(1)) && (LitInt(1) <= Seq#Length(v_91))));
  assert {:msg "index out of range"} ((((((((((((((!((v_85 == v_86)) && is#_module.Color.Blue(v_85)) && (LitInt(0) < _module.Color.v(v_85))) && Set#Subset(v_87, v_88)) && Set#Disjoint(v_87, v_88)) && v_87[Box_Int(LitInt(3))]) && !(Map#Domain(v_89)[Box_Int(LitInt(4))])) && (Set#Subset(v_87, Set#Union(v_87, v_88)) && !(Set#Equal(v_87, Set#Union(v_87, v_88))))) && (LitInt(0) < Unbox_Int(Map#Elements(v_89)[Box_Int(LitInt(3))]))) && (1.0 <= (v_90 / v_90))) && ((Seq#Length(v_91) <= Seq#Length(Seq#Append(v_91, v_91))) && Seq#SameUntil(v_91, Seq#Append(v_91, v_91), Seq#Length(v_91)))) && (char#ToInt(LitChar(char#FromInt(97))) < char#ToInt(LitChar(char#FromInt(98))))) && ((v_85 == v_86) <==> Set#Equal(v_87, v_88))) && (Seq#Rank(Seq#Drop(v_91, LitInt(1))) < Seq#Rank(v_91))) ==> ((0 <= LitInt(0)) && (LitInt(0) < Seq#Length(v_91))));
  res_35 := ((((((((((((((!((v_85 == v_86)) && is#_module.Color.Blue(v_85)) && (LitInt(0) < _module.Color.v(v_85))) && Set#Subset(v_87, v_88)) && Set#Disjoint(v_87, v_88)) && v_87[Box_Int(LitInt(3))]) && !(Map#Domain(v_89)[Box_Int(LitInt(4))])) && (Set#Subset(v_87, Set#Union(v_87, v_88)) && !(Set#Equal(v_87, Set#Union(v_87, v_88))))) && (LitInt(0) < Unbox_Int(Map#Elements(v_89)[Box_Int(LitInt(3))]))) && (1.0 <= (v_90 / v_90))) && ((Seq#Length(v_91) <= Seq#Length(Seq#Append(v_91, v_91))) && Seq#SameUntil(v_91, Seq#Append(v_91, v_91), Seq#Length(v_91)))) && (char#ToInt(LitChar(char#FromInt(97))) < char#ToInt(LitChar(char#FromInt(98))))) && ((v_85 == v_86) <==> Set#Equal(v_87, v_88))) && (Seq#Rank(Seq#Drop(v_91, LitInt(1))) < Seq#Rank(v_91))) && (LitInt(0) < Unbox_Int(Seq#Index(v_91, LitInt(0)))));
  assume (_module.__default.Relations(v_85, v_86, v_87, v_88, v_89, v_90, v_91) == res_35);
}

procedure {:verboseName "M (well-formedness)"} CheckWellformed$$_module.__default.M(v_92: Seq, v_93: int, v_94: int)
{
  var v_95: bool;
  assert {:msg "index out of range"} (((LitInt(5) < Seq#Length(v_92)) && (LitInt(0) < v_93)) ==> ((0 <= LitInt(0)) && (LitInt(0) < Seq#Length(v_92))));
  assert {:msg "possible division by zero"} (((LitInt(5) < Seq#Length(v_92)) && (LitInt(0) < v_93)) ==> (v_93 != 0));
  assert {:msg "index out of range"} ((((LitInt(5) < Seq#Length(v_92)) && (LitInt(0) < v_93)) && (LitInt(0) < Div(Unbox_Int(Seq#Index(v_92, LitInt(0))), v_93))) ==> (forall wq_114: int :: (((LitInt(0) <= wq_114) && (wq_114 < Seq#Length(v_92))) ==> ((0 <= wq_114) && (wq_114 < Seq#Length(v_92))))));
  assert {:msg "index out of range"} (((((LitInt(5) < Seq#Length(v_92)) && (LitInt(0) < v_93)) && (LitInt(0) < Div(Unbox_Int(Seq#Index(v_92, LitInt(0))), v_93))) && (forall q_114: int :: { Seq#Index(v_92, q_114) } (((LitInt(0) <= q_114) && (q_114 < Seq#Length(v_92))) ==> (LitInt(0) < Unbox_Int(Seq#Index(v_92, q_114)))))) ==> ((0 <= LitInt(1)) && (LitInt(1) < Seq#Length(v_92))));
  assert {:msg "function precondition could not be proved"} (((((LitInt(5) < Seq#Length(v_92)) && (LitInt(0) < v_93)) && (LitInt(0) < Div(Unbox_Int(Seq#Index(v_92, LitInt(0))), v_93))) && (forall q_114: int :: { Seq#Index(v_92, q_114) } (((LitInt(0) <= q_114) && (q_114 < Seq#Length(v_92))) ==> (LitInt(0) < Unbox_Int(Seq#Index(v_92, q_114)))))) ==> _module.__default.P#pre(Unbox_Int(Seq#Index(v_92, LitInt(1)))));
  assume ((LitInt(5) < Seq#Length(v_92)) ==> ((LitInt(0) < v_93) ==> ((LitInt(0) < Div(Unbox_Int(Seq#Index(v_92, LitInt(0))), v_93)) ==> ((forall q_114: int :: { Seq#Index(v_92, q_114) } (((LitInt(0) <= q_114) && (q_114 < Seq#Length(v_92))) ==> (LitInt(0) < Unbox_Int(Seq#Index(v_92, q_114))))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_92, LitInt(1))))))));
  assume (((((LitInt(5) < Seq#Length(v_92)) && (LitInt(0) < v_93)) && (LitInt(0) < Div(Unbox_Int(Seq#Index(v_92, LitInt(0))), v_93))) && (forall q_114: int :: { Seq#Index(v_92, q_114) } (((LitInt(0) <= q_114) && (q_114 < Seq#Length(v_92))) ==> (LitInt(0) < Unbox_Int(Seq#Index(v_92, q_114)))))) && (_module.__default.P(Unbox_Int(Seq#Index(v_92, LitInt(1)))) && (LitInt(3) < Unbox_Int(Seq#Index(v_92, LitInt(1))))));
  assert {:msg "index out of range"} (v_95 ==> ((0 <= LitInt(0)) && (LitInt(0) < Seq#Length(v_92))));
  assert {:msg "index out of range"} (v_95 ==> ((v_93 < Unbox_Int(Seq#Index(v_92, LitInt(0)))) ==> ((0 <= LitInt(1)) && (LitInt(1) < Seq#Length(v_92)))));
  assert {:msg "possible division by zero"} (v_95 ==> ((v_93 < Unbox_Int(Seq#Index(v_92, LitInt(0)))) ==> (v_93 != 0)));
  assert {:msg "index out of range"} (v_95 ==> (((v_93 < Unbox_Int(Seq#Index(v_92, LitInt(0)))) && (v_94 < Div(Unbox_Int(Seq#Index(v_92, LitInt(1))), v_93))) ==> ((0 <= LitInt(2)) && (LitInt(2) < Seq#Length(v_92)))));
  assert {:msg "function precondition could not be proved"} (v_95 ==> (((v_93 < Unbox_Int(Seq#Index(v_92, LitInt(0)))) && (v_94 < Div(Unbox_Int(Seq#Index(v_92, LitInt(1))), v_93))) ==> _module.__default.P#pre(Unbox_Int(Seq#Index(v_92, LitInt(2))))));
  assume (v_95 ==> ((v_93 < Unbox_Int(Seq#Index(v_92, LitInt(0)))) ==> ((v_94 < Div(Unbox_Int(Seq#Index(v_92, LitInt(1))), v_93)) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_92, LitInt(2)))))));
  assume (v_95 ==> (((v_93 < Unbox_Int(Seq#Index(v_92, LitInt(0)))) && (v_94 < Div(Unbox_Int(Seq#Index(v_92, LitInt(1))), v_93))) && _module.__default.P(Unbox_Int(Seq#Index(v_92, LitInt(2))))));
}

procedure {:verboseName "M (correctness)"} Impl$$_module.__default.M(v_92: Seq, v_93: int, v_94: int)
{
  var v_95: bool;
  var $defass_ret_95: bool;
  assume ((LitInt(5) < Seq#Length(v_92)) ==> ((LitInt(0) < v_93) ==> ((LitInt(0) < Div(Unbox_Int(Seq#Index(v_92, LitInt(0))), v_93)) ==> ((forall q_114: int :: { Seq#Index(v_92, q_114) } (((LitInt(0) <= q_114) && (q_114 < Seq#Length(v_92))) ==> (LitInt(0) < Unbox_Int(Seq#Index(v_92, q_114))))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_92, LitInt(1))))))));
  assume (((((LitInt(5) < Seq#Length(v_92)) && (LitInt(0) < v_93)) && (LitInt(0) < Div(Unbox_Int(Seq#Index(v_92, LitInt(0))), v_93))) && (forall q_114: int :: { Seq#Index(v_92, q_114) } (((LitInt(0) <= q_114) && (q_114 < Seq#Length(v_92))) ==> (LitInt(0) < Unbox_Int(Seq#Index(v_92, q_114)))))) && (_module.__default.P(Unbox_Int(Seq#Index(v_92, LitInt(1)))) && (LitInt(3) < Unbox_Int(Seq#Index(v_92, LitInt(1))))));
  assert {:msg "index out of range"} ((0 <= LitInt(0)) && (LitInt(0) < Seq#Length(v_92)));
  assert {:msg "index out of range"} ((v_93 < Unbox_Int(Seq#Index(v_92, LitInt(0)))) ==> ((0 <= LitInt(1)) && (LitInt(1) < Seq#Length(v_92))));
  assert {:msg "possible division by zero"} ((v_93 < Unbox_Int(Seq#Index(v_92, LitInt(0)))) ==> (v_93 != 0));
  assert {:msg "index out of range"} (((v_93 < Unbox_Int(Seq#Index(v_92, LitInt(0)))) && (v_94 < Div(Unbox_Int(Seq#Index(v_92, LitInt(1))), v_93))) ==> ((0 <= LitInt(2)) && (LitInt(2) < Seq#Length(v_92))));
  assert {:msg "function precondition could not be proved"} (((v_93 < Unbox_Int(Seq#Index(v_92, LitInt(0)))) && (v_94 < Div(Unbox_Int(Seq#Index(v_92, LitInt(1))), v_93))) ==> _module.__default.P#pre(Unbox_Int(Seq#Index(v_92, LitInt(2)))));
  assume ((v_93 < Unbox_Int(Seq#Index(v_92, LitInt(0)))) ==> ((v_94 < Div(Unbox_Int(Seq#Index(v_92, LitInt(1))), v_93)) ==> (_module.__default.P#canCall(Unbox_Int(Seq#Index(v_92, LitInt(2)))) && (_module.__default.P(Unbox_Int(Seq#Index(v_92, LitInt(2)))) ==> Requires#1(LambdaHandle_46(v_93), Box_Int(LitInt(3)))))));
  assert {:msg "index out of range"} (((((v_93 < Unbox_Int(Seq#Index(v_92, LitInt(0)))) && (v_94 < Div(Unbox_Int(Seq#Index(v_92, LitInt(1))), v_93))) && _module.__default.P(Unbox_Int(Seq#Index(v_92, LitInt(2))))) && (LitInt(0) < Unbox_Int(Apply#1(LambdaHandle_46(v_93), Box_Int(LitInt(3)))))) ==> ((0 <= LitInt(3)) && (LitInt(3) < Seq#Length(v_92))));
  assume ((v_93 < Unbox_Int(Seq#Index(v_92, LitInt(0)))) ==> ((v_94 < Div(Unbox_Int(Seq#Index(v_92, LitInt(1))), v_93)) ==> (_module.__default.P#canCall(Unbox_Int(Seq#Index(v_92, LitInt(2)))) && (_module.__default.P(Unbox_Int(Seq#Index(v_92, LitInt(2)))) ==> Requires#1(LambdaHandle_46(v_93), Box_Int(LitInt(3)))))));
  assert {:msg "possible division by zero"} (((((v_93 < Unbox_Int(Seq#Index(v_92, LitInt(0)))) && (v_94 < Div(Unbox_Int(Seq#Index(v_92, LitInt(1))), v_93))) && _module.__default.P(Unbox_Int(Seq#Index(v_92, LitInt(2))))) && (LitInt(0) < Unbox_Int(Apply#1(LambdaHandle_46(v_93), Box_Int(LitInt(3)))))) ==> (v_93 != 0));
  assume ((v_93 < Unbox_Int(Seq#Index(v_92, LitInt(0)))) ==> ((v_94 < Div(Unbox_Int(Seq#Index(v_92, LitInt(1))), v_93)) ==> (_module.__default.P#canCall(Unbox_Int(Seq#Index(v_92, LitInt(2)))) && (_module.__default.P(Unbox_Int(Seq#Index(v_92, LitInt(2)))) ==> Requires#1(LambdaHandle_46(v_93), Box_Int(LitInt(3)))))));
  v_95 := (((((v_93 < Unbox_Int(Seq#Index(v_92, LitInt(0)))) && (v_94 < Div(Unbox_Int(Seq#Index(v_92, LitInt(1))), v_93))) && _module.__default.P(Unbox_Int(Seq#Index(v_92, LitInt(2))))) && (LitInt(0) < Unbox_Int(Apply#1(LambdaHandle_46(v_93), Box_Int(LitInt(3)))))) && (LitInt(0) < Div(Unbox_Int(Seq#Index(v_92, LitInt(3))), v_93)));
  $defass_ret_95 := true;
  assert {:msg "variable 'r', which is subject to definite-assignment rules, might be uninitialized here"} $defass_ret_95;
  assert {:msg "index out of range"} (!(v_95) ==> ((0 <= LitInt(0)) && (LitInt(0) < Seq#Length(v_92))));
  assert {:msg "possible division by zero"} (!(v_95) ==> (v_93 != 0));
  assert {:msg "index out of range"} (!((v_95 || (LitInt(0) < Div(Unbox_Int(Seq#Index(v_92, LitInt(0))), v_93)))) ==> ((0 <= LitInt(1)) && (LitInt(1) < Seq#Length(v_92))));
  assert {:msg "function precondition could not be proved"} (!((v_95 || (LitInt(0) < Div(Unbox_Int(Seq#Index(v_92, LitInt(0))), v_93)))) ==> _module.__default.P#pre(Unbox_Int(Seq#Index(v_92, LitInt(1)))));
  assume (!(v_95) ==> (!((LitInt(0) < Div(Unbox_Int(Seq#Index(v_92, LitInt(0))), v_93))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_92, LitInt(1))))));
  assert {:msg "assertion might not hold"} (((v_95 || (LitInt(0) < Div(Unbox_Int(Seq#Index(v_92, LitInt(0))), v_93))) || _module.__default.P(Unbox_Int(Seq#Index(v_92, LitInt(1))))) || (LitInt(0) < Set#Card(Comp_69(v_93))));
  assume (!(v_95) ==> (!((LitInt(0) < Div(Unbox_Int(Seq#Index(v_92, LitInt(0))), v_93))) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_92, LitInt(1))))));
  assume (((v_95 || (LitInt(0) < Div(Unbox_Int(Seq#Index(v_92, LitInt(0))), v_93))) || _module.__default.P(Unbox_Int(Seq#Index(v_92, LitInt(1))))) || (LitInt(0) < Set#Card(Comp_70(v_93))));
  assert {:msg "out-parameter 'r', which is subject to definite-assignment rules, might be uninitialized at this return point"} $defass_ret_95;
  assume (v_95 ==> ((v_93 < Unbox_Int(Seq#Index(v_92, LitInt(0)))) ==> ((v_94 < Div(Unbox_Int(Seq#Index(v_92, LitInt(1))), v_93)) ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_92, LitInt(2)))))));
  assert {:msg "a postcondition could not be proved on this return path"} (v_95 ==> (v_93 < Unbox_Int(Seq#Index(v_92, LitInt(0)))));
  assert {:msg "a postcondition could not be proved on this return path"} (v_95 ==> (v_94 < Div(Unbox_Int(Seq#Index(v_92, LitInt(1))), v_93)));
  assume (v_95 ==> _module.__default.P#canCall(Unbox_Int(Seq#Index(v_92, LitInt(2)))));
  assert {:msg "a postcondition could not be proved on this return path"} (v_95 ==> (_module.__default.P(Unbox_Int(Seq#Index(v_92, LitInt(2)))) || (_module.__default.P#canCall(Unbox_Int(Seq#Index(v_92, LitInt(2)))) && (LitInt(3) < Unbox_Int(Seq#Index(v_92, LitInt(2)))))));
}
