
// === bayleaf lowered declarations ===

function $Alloc#SetRef(h: Heap, s: [Box]bool): bool;
axiom (forall h: Heap, s: [Box]bool, $bx: Box :: { $Alloc#SetRef(h, s), s[$bx] } (($Alloc#SetRef(h, s) && s[$bx]) ==> ((Unbox_Ref($bx) == null) || Unbox_Bool(read(h, Unbox_Ref($bx), alloc)))));
axiom (forall h: Heap, k: Heap, s: [Box]bool :: { $HeapSucc(h, k), $Alloc#SetRef(h, s) } (($HeapSucc(h, k) && $Alloc#SetRef(h, s)) ==> $Alloc#SetRef(k, s)));
function $Alloc#SeqRef(h: Heap, q: Seq): bool;
axiom (forall h: Heap, q: Seq, $i: int :: { $Alloc#SeqRef(h, q), Seq#Index(q, $i) } (($Alloc#SeqRef(h, q) && ((0 <= $i) && ($i < Seq#Length(q)))) ==> ((Unbox_Ref(Seq#Index(q, $i)) == null) || Unbox_Bool(read(h, Unbox_Ref(Seq#Index(q, $i)), alloc)))));
axiom (forall h: Heap, k: Heap, q: Seq :: { $HeapSucc(h, k), $Alloc#SeqRef(h, q) } (($HeapSucc(h, k) && $Alloc#SeqRef(h, q)) ==> $Alloc#SeqRef(k, q)));
const unique _module.Cell.data: Field;
axiom (FDim(_module.Cell.data) == 0);
function _module.__default.F(v_0: int): int;
function _module.__default.F#canCall(v_0: int): bool;
function _module.__default.F#requires(v_0: int): bool;
axiom (forall v_0: int :: { _module.__default.F#requires(v_0) } (_module.__default.F#requires(v_0) == true));
axiom (forall v_0: int :: { _module.__default.F#requires(v_0) } (_module.__default.F#requires(v_0) ==> _module.__default.F#canCall(v_0)));
axiom (forall v_0: int :: { _module.__default.F(v_0) } _module.__default.F#canCall(v_0));
axiom (forall v_0: int :: { _module.__default.F(v_0) } (_module.__default.F#canCall(v_0) ==> (_module.__default.F(v_0) == (v_0 + 1))));
function _module.__default.P(v_1: int): bool;
function _module.__default.P#canCall(v_1: int): bool;
function _module.__default.P#requires(v_1: int): bool;
axiom (forall v_1: int :: { _module.__default.P#requires(v_1) } (_module.__default.P#requires(v_1) == true));
axiom (forall v_1: int :: { _module.__default.P#requires(v_1) } (_module.__default.P#requires(v_1) ==> _module.__default.P#canCall(v_1)));
axiom (forall v_1: int :: { _module.__default.P(v_1) } _module.__default.P#canCall(v_1));
axiom (forall v_1: int :: { _module.__default.P(v_1) } (_module.__default.P#canCall(v_1) ==> (_module.__default.P(v_1) == (LitInt(3) < v_1))));
function _module.__default.Q(v_2: int, v_3: int): bool;
function _module.__default.Q#canCall(v_2: int, v_3: int): bool;
function _module.__default.Q#requires(v_2: int, v_3: int): bool;
axiom (forall v_2: int, v_3: int :: { _module.__default.Q#requires(v_2, v_3) } (_module.__default.Q#requires(v_2, v_3) == (LitInt(0) < v_2)));
axiom (forall v_2: int, v_3: int :: { _module.__default.Q#requires(v_2, v_3) } (_module.__default.Q#requires(v_2, v_3) ==> _module.__default.Q#canCall(v_2, v_3)));
axiom (forall v_2: int, v_3: int :: { _module.__default.Q(v_2, v_3) } ((LitInt(0) < v_2) ==> _module.__default.Q#canCall(v_2, v_3)));
axiom (forall v_2: int, v_3: int :: { _module.__default.Q(v_2, v_3) } (_module.__default.Q#canCall(v_2, v_3) ==> (_module.__default.Q(v_2, v_3) == (v_3 < v_2))));
function _module.__default.Same($ty_0: int, v_4: Box, v_5: Box): bool;
function _module.__default.Same#canCall($ty_0: int, v_4: Box, v_5: Box): bool;
function _module.__default.Same#requires($ty_0: int, v_4: Box, v_5: Box): bool;
axiom (forall $ty_0: int, v_4: Box, v_5: Box :: { _module.__default.Same#requires($ty_0, v_4, v_5) } (_module.__default.Same#requires($ty_0, v_4, v_5) == true));
axiom (forall $ty_0: int, v_4: Box, v_5: Box :: { _module.__default.Same#requires($ty_0, v_4, v_5) } (_module.__default.Same#requires($ty_0, v_4, v_5) ==> _module.__default.Same#canCall($ty_0, v_4, v_5)));
axiom (forall $ty_0: int, v_4: Box, v_5: Box :: { _module.__default.Same($ty_0, v_4, v_5) } _module.__default.Same#canCall($ty_0, v_4, v_5));
axiom (forall $ty_0: int, v_4: Box, v_5: Box :: { _module.__default.Same($ty_0, v_4, v_5) } (_module.__default.Same#canCall($ty_0, v_4, v_5) ==> (_module.__default.Same($ty_0, v_4, v_5) == (v_4 == v_5))));
function _module.__default.ReadsCell($Heap: Heap, v_6: ref): bool;
function _module.__default.ReadsCell#canCall($Heap: Heap, v_6: ref): bool;
function _module.__default.ReadsCell#requires($Heap: Heap, v_6: ref): bool;
axiom (forall $Heap: Heap, v_6: ref :: { _module.__default.ReadsCell#requires($Heap, v_6) } (_module.__default.ReadsCell#requires($Heap, v_6) == (v_6 != null)));
axiom (forall $Heap: Heap, v_6: ref :: { _module.__default.ReadsCell#requires($Heap, v_6) } (_module.__default.ReadsCell#requires($Heap, v_6) ==> _module.__default.ReadsCell#canCall($Heap, v_6)));
axiom (forall $Heap: Heap, v_6: ref :: { _module.__default.ReadsCell($Heap, v_6) } ((v_6 != null) ==> _module.__default.ReadsCell#canCall($Heap, v_6)));
axiom (forall $Heap: Heap, v_6: ref :: { _module.__default.ReadsCell($Heap, v_6) } (_module.__default.ReadsCell#canCall($Heap, v_6) ==> (_module.__default.ReadsCell($Heap, v_6) == (LitInt(0) < Unbox_Int(read($Heap, v_6, _module.Cell.data))))));
axiom (forall $h0: Heap, $h1: Heap, v_6: ref :: { $IsHeapAnchor($h0), $HeapSucc($h0, $h1), _module.__default.ReadsCell($h1, v_6) } ((((((($IsGoodHeap($h0) && $IsGoodHeap($h1)) && $IsHeapAnchor($h0)) && $HeapSucc($h0, $h1)) && (v_6 != null)) && ((v_6 == null) || Unbox_Bool(read($h0, v_6, alloc)))) && (forall $o: ref :: { $h0[$o] } { $h1[$o] } (((($o != null) && Unbox_Bool(read($h0, $o, alloc))) && ($o == v_6)) ==> ($h0[$o] == $h1[$o])))) ==> ((_module.__default.ReadsCell($h0, v_6) == _module.__default.ReadsCell($h1, v_6)) && (_module.__default.ReadsCell#canCall($h0, v_6) == _module.__default.ReadsCell#canCall($h1, v_6)))));
function _module.__default.AndCalls(v_7: int, v_8: int): bool;
function _module.__default.AndCalls#canCall(v_7: int, v_8: int): bool;
function _module.__default.AndCalls#requires(v_7: int, v_8: int): bool;
axiom (forall v_7: int, v_8: int :: { _module.__default.AndCalls#requires(v_7, v_8) } (_module.__default.AndCalls#requires(v_7, v_8) == true));
axiom (forall v_7: int, v_8: int :: { _module.__default.AndCalls#requires(v_7, v_8) } (_module.__default.AndCalls#requires(v_7, v_8) ==> _module.__default.AndCalls#canCall(v_7, v_8)));
axiom (forall v_7: int, v_8: int :: { _module.__default.AndCalls(v_7, v_8) } _module.__default.AndCalls#canCall(v_7, v_8));
axiom (forall v_7: int, v_8: int :: { _module.__default.AndCalls(v_7, v_8) } (_module.__default.AndCalls#canCall(v_7, v_8) ==> ((((((_module.__default.P#canCall(v_7) && (_module.__default.P(v_7) ==> _module.__default.P#canCall(v_8))) && (((_module.__default.P(v_7) && _module.__default.P(v_8)) && (LitInt(0) < v_7)) ==> _module.__default.Q#canCall(v_7, v_8))) && ((((_module.__default.P(v_7) && _module.__default.P(v_8)) && (LitInt(0) < v_7)) && _module.__default.Q(v_7, v_8)) ==> _module.__default.F#canCall(v_7))) && (((((_module.__default.P(v_7) && _module.__default.P(v_8)) && (LitInt(0) < v_7)) && _module.__default.Q(v_7, v_8)) && (v_8 < _module.__default.F(v_7))) ==> _module.__default.F#canCall(v_8))) && (((((_module.__default.P(v_7) && _module.__default.P(v_8)) && (LitInt(0) < v_7)) && _module.__default.Q(v_7, v_8)) && (v_8 < _module.__default.F(v_7))) ==> _module.__default.P#canCall(_module.__default.F(v_8)))) && (_module.__default.AndCalls(v_7, v_8) == (((((_module.__default.P(v_7) && _module.__default.P(v_8)) && (LitInt(0) < v_7)) && _module.__default.Q(v_7, v_8)) && (v_8 < _module.__default.F(v_7))) && _module.__default.P(_module.__default.F(v_8)))))));
function _module.__default.OrCalls(v_9: int, v_10: int): bool;
function _module.__default.OrCalls#canCall(v_9: int, v_10: int): bool;
function _module.__default.OrCalls#requires(v_9: int, v_10: int): bool;
axiom (forall v_9: int, v_10: int :: { _module.__default.OrCalls#requires(v_9, v_10) } (_module.__default.OrCalls#requires(v_9, v_10) == true));
axiom (forall v_9: int, v_10: int :: { _module.__default.OrCalls#requires(v_9, v_10) } (_module.__default.OrCalls#requires(v_9, v_10) ==> _module.__default.OrCalls#canCall(v_9, v_10)));
axiom (forall v_9: int, v_10: int :: { _module.__default.OrCalls(v_9, v_10) } _module.__default.OrCalls#canCall(v_9, v_10));
axiom (forall v_9: int, v_10: int :: { _module.__default.OrCalls(v_9, v_10) } (_module.__default.OrCalls#canCall(v_9, v_10) ==> ((((((_module.__default.P#canCall(v_9) && (!(_module.__default.P(v_9)) ==> _module.__default.P#canCall(v_10))) && (!(((_module.__default.P(v_9) || _module.__default.P(v_10)) || (v_9 <= LitInt(0)))) ==> _module.__default.Q#canCall(v_9, v_10))) && (!((((_module.__default.P(v_9) || _module.__default.P(v_10)) || (v_9 <= LitInt(0))) || _module.__default.Q(v_9, v_10))) ==> _module.__default.F#canCall(v_9))) && (!(((((_module.__default.P(v_9) || _module.__default.P(v_10)) || (v_9 <= LitInt(0))) || _module.__default.Q(v_9, v_10)) || (v_10 < _module.__default.F(v_9)))) ==> _module.__default.F#canCall(v_10))) && (!(((((_module.__default.P(v_9) || _module.__default.P(v_10)) || (v_9 <= LitInt(0))) || _module.__default.Q(v_9, v_10)) || (v_10 < _module.__default.F(v_9)))) ==> _module.__default.P#canCall(_module.__default.F(v_10)))) && (_module.__default.OrCalls(v_9, v_10) == (((((_module.__default.P(v_9) || _module.__default.P(v_10)) || (v_9 <= LitInt(0))) || _module.__default.Q(v_9, v_10)) || (v_10 < _module.__default.F(v_9))) || _module.__default.P(_module.__default.F(v_10)))))));
function _module.__default.ImpliesRight(v_11: int, v_12: int): bool;
function _module.__default.ImpliesRight#canCall(v_11: int, v_12: int): bool;
function _module.__default.ImpliesRight#requires(v_11: int, v_12: int): bool;
axiom (forall v_11: int, v_12: int :: { _module.__default.ImpliesRight#requires(v_11, v_12) } (_module.__default.ImpliesRight#requires(v_11, v_12) == true));
axiom (forall v_11: int, v_12: int :: { _module.__default.ImpliesRight#requires(v_11, v_12) } (_module.__default.ImpliesRight#requires(v_11, v_12) ==> _module.__default.ImpliesRight#canCall(v_11, v_12)));
axiom (forall v_11: int, v_12: int :: { _module.__default.ImpliesRight(v_11, v_12) } _module.__default.ImpliesRight#canCall(v_11, v_12));
axiom (forall v_11: int, v_12: int :: { _module.__default.ImpliesRight(v_11, v_12) } (_module.__default.ImpliesRight#canCall(v_11, v_12) ==> ((((((LitInt(0) < v_11) ==> _module.__default.P#canCall(v_12)) && (((LitInt(0) < v_11) && _module.__default.P(v_12)) ==> _module.__default.Q#canCall(v_11, v_12))) && ((((LitInt(0) < v_11) && _module.__default.P(v_12)) && _module.__default.Q(v_11, v_12)) ==> _module.__default.F#canCall(v_11))) && ((((LitInt(0) < v_11) && _module.__default.P(v_12)) && _module.__default.Q(v_11, v_12)) ==> _module.__default.P#canCall(_module.__default.F(v_11)))) && (_module.__default.ImpliesRight(v_11, v_12) == ((LitInt(0) < v_11) ==> (_module.__default.P(v_12) ==> (_module.__default.Q(v_11, v_12) ==> _module.__default.P(_module.__default.F(v_11)))))))));
function _module.__default.ImpliesLeft(v_13: int, v_14: int): bool;
function _module.__default.ImpliesLeft#canCall(v_13: int, v_14: int): bool;
function _module.__default.ImpliesLeft#requires(v_13: int, v_14: int): bool;
axiom (forall v_13: int, v_14: int :: { _module.__default.ImpliesLeft#requires(v_13, v_14) } (_module.__default.ImpliesLeft#requires(v_13, v_14) == true));
axiom (forall v_13: int, v_14: int :: { _module.__default.ImpliesLeft#requires(v_13, v_14) } (_module.__default.ImpliesLeft#requires(v_13, v_14) ==> _module.__default.ImpliesLeft#canCall(v_13, v_14)));
axiom (forall v_13: int, v_14: int :: { _module.__default.ImpliesLeft(v_13, v_14) } _module.__default.ImpliesLeft#canCall(v_13, v_14));
axiom (forall v_13: int, v_14: int :: { _module.__default.ImpliesLeft(v_13, v_14) } (_module.__default.ImpliesLeft#canCall(v_13, v_14) ==> ((((((LitInt(0) < v_13) ==> _module.__default.P#canCall(v_14)) && (((LitInt(0) < v_13) ==> _module.__default.P(v_14)) ==> _module.__default.P#canCall(v_13))) && ((((LitInt(0) < v_13) ==> _module.__default.P(v_14)) ==> _module.__default.P(v_13)) ==> _module.__default.F#canCall(v_13))) && ((((LitInt(0) < v_13) ==> _module.__default.P(v_14)) ==> _module.__default.P(v_13)) ==> _module.__default.P#canCall(_module.__default.F(v_13)))) && (_module.__default.ImpliesLeft(v_13, v_14) == ((((LitInt(0) < v_13) ==> _module.__default.P(v_14)) ==> _module.__default.P(v_13)) ==> _module.__default.P(_module.__default.F(v_13)))))));
function _module.__default.ExpliesTop(v_15: int, v_16: int): bool;
function _module.__default.ExpliesTop#canCall(v_15: int, v_16: int): bool;
function _module.__default.ExpliesTop#requires(v_15: int, v_16: int): bool;
axiom (forall v_15: int, v_16: int :: { _module.__default.ExpliesTop#requires(v_15, v_16) } (_module.__default.ExpliesTop#requires(v_15, v_16) == true));
axiom (forall v_15: int, v_16: int :: { _module.__default.ExpliesTop#requires(v_15, v_16) } (_module.__default.ExpliesTop#requires(v_15, v_16) ==> _module.__default.ExpliesTop#canCall(v_15, v_16)));
axiom (forall v_15: int, v_16: int :: { _module.__default.ExpliesTop(v_15, v_16) } _module.__default.ExpliesTop#canCall(v_15, v_16));
axiom (forall v_15: int, v_16: int :: { _module.__default.ExpliesTop(v_15, v_16) } (_module.__default.ExpliesTop#canCall(v_15, v_16) ==> ((((_module.__default.F#canCall(v_15) && _module.__default.P#canCall(_module.__default.F(v_15))) && _module.__default.P#canCall(v_16)) && _module.__default.P#canCall(v_15)) && (_module.__default.ExpliesTop(v_15, v_16) == ((LitInt(0) < v_15) ==> (_module.__default.P(v_15) ==> (_module.__default.P(v_16) ==> _module.__default.P(_module.__default.F(v_15)))))))));
function _module.__default.ExpliesInSpine(v_17: int, v_18: int): bool;
function _module.__default.ExpliesInSpine#canCall(v_17: int, v_18: int): bool;
function _module.__default.ExpliesInSpine#requires(v_17: int, v_18: int): bool;
axiom (forall v_17: int, v_18: int :: { _module.__default.ExpliesInSpine#requires(v_17, v_18) } (_module.__default.ExpliesInSpine#requires(v_17, v_18) == true));
axiom (forall v_17: int, v_18: int :: { _module.__default.ExpliesInSpine#requires(v_17, v_18) } (_module.__default.ExpliesInSpine#requires(v_17, v_18) ==> _module.__default.ExpliesInSpine#canCall(v_17, v_18)));
axiom (forall v_17: int, v_18: int :: { _module.__default.ExpliesInSpine(v_17, v_18) } _module.__default.ExpliesInSpine#canCall(v_17, v_18));
axiom (forall v_17: int, v_18: int :: { _module.__default.ExpliesInSpine(v_17, v_18) } (_module.__default.ExpliesInSpine#canCall(v_17, v_18) ==> (((((((_module.__default.P#canCall(v_17) && _module.__default.P#canCall(v_18)) && (((LitInt(0) < v_17) ==> (_module.__default.P(v_18) ==> _module.__default.P(v_17))) ==> _module.__default.F#canCall(v_17))) && (((LitInt(0) < v_17) ==> (_module.__default.P(v_18) ==> _module.__default.P(v_17))) ==> _module.__default.P#canCall(_module.__default.F(v_17)))) && ((((LitInt(0) < v_17) ==> (_module.__default.P(v_18) ==> _module.__default.P(v_17))) && _module.__default.P(_module.__default.F(v_17))) ==> _module.__default.F#canCall(v_18))) && ((((LitInt(0) < v_17) ==> (_module.__default.P(v_18) ==> _module.__default.P(v_17))) && _module.__default.P(_module.__default.F(v_17))) ==> _module.__default.P#canCall(_module.__default.F(v_18)))) && ((((((LitInt(0) < v_17) ==> (_module.__default.P(v_18) ==> _module.__default.P(v_17))) && _module.__default.P(_module.__default.F(v_17))) && _module.__default.P(_module.__default.F(v_18))) && (LitInt(0) < v_18)) ==> _module.__default.P#canCall((v_17 + v_18)))) && (_module.__default.ExpliesInSpine(v_17, v_18) == ((((((LitInt(0) < v_17) ==> (_module.__default.P(v_18) ==> _module.__default.P(v_17))) && _module.__default.P(_module.__default.F(v_17))) && _module.__default.P(_module.__default.F(v_18))) && (LitInt(0) < v_18)) && _module.__default.P((v_17 + v_18)))))));
function _module.__default.EquivInSpine(v_19: int, v_20: int): bool;
function _module.__default.EquivInSpine#canCall(v_19: int, v_20: int): bool;
function _module.__default.EquivInSpine#requires(v_19: int, v_20: int): bool;
axiom (forall v_19: int, v_20: int :: { _module.__default.EquivInSpine#requires(v_19, v_20) } (_module.__default.EquivInSpine#requires(v_19, v_20) == true));
axiom (forall v_19: int, v_20: int :: { _module.__default.EquivInSpine#requires(v_19, v_20) } (_module.__default.EquivInSpine#requires(v_19, v_20) ==> _module.__default.EquivInSpine#canCall(v_19, v_20)));
axiom (forall v_19: int, v_20: int :: { _module.__default.EquivInSpine(v_19, v_20) } _module.__default.EquivInSpine#canCall(v_19, v_20));
axiom (forall v_19: int, v_20: int :: { _module.__default.EquivInSpine(v_19, v_20) } (_module.__default.EquivInSpine#canCall(v_19, v_20) ==> (((((((_module.__default.P#canCall(v_19) && _module.__default.P#canCall(v_20)) && ((_module.__default.P(v_19) <==> _module.__default.P(v_20)) ==> _module.__default.F#canCall(v_19))) && ((_module.__default.P(v_19) <==> _module.__default.P(v_20)) ==> _module.__default.P#canCall(_module.__default.F(v_19)))) && (((_module.__default.P(v_19) <==> _module.__default.P(v_20)) && _module.__default.P(_module.__default.F(v_19))) ==> _module.__default.F#canCall(v_20))) && (((_module.__default.P(v_19) <==> _module.__default.P(v_20)) && _module.__default.P(_module.__default.F(v_19))) ==> _module.__default.P#canCall(_module.__default.F(v_20)))) && ((((_module.__default.P(v_19) <==> _module.__default.P(v_20)) && _module.__default.P(_module.__default.F(v_19))) && _module.__default.P(_module.__default.F(v_20))) ==> _module.__default.P#canCall((v_19 + v_20)))) && (_module.__default.EquivInSpine(v_19, v_20) == ((((_module.__default.P(v_19) <==> _module.__default.P(v_20)) && _module.__default.P(_module.__default.F(v_19))) && _module.__default.P(_module.__default.F(v_20))) && _module.__default.P((v_19 + v_20)))))));
function _module.__default.Mixed(v_21: int, v_22: int): bool;
function _module.__default.Mixed#canCall(v_21: int, v_22: int): bool;
function _module.__default.Mixed#requires(v_21: int, v_22: int): bool;
axiom (forall v_21: int, v_22: int :: { _module.__default.Mixed#requires(v_21, v_22) } (_module.__default.Mixed#requires(v_21, v_22) == true));
axiom (forall v_21: int, v_22: int :: { _module.__default.Mixed#requires(v_21, v_22) } (_module.__default.Mixed#requires(v_21, v_22) ==> _module.__default.Mixed#canCall(v_21, v_22)));
axiom (forall v_21: int, v_22: int :: { _module.__default.Mixed(v_21, v_22) } _module.__default.Mixed#canCall(v_21, v_22));
axiom (forall v_21: int, v_22: int :: { _module.__default.Mixed(v_21, v_22) } (_module.__default.Mixed#canCall(v_21, v_22) ==> (((((((((LitInt(0) < v_21) ==> _module.__default.P#canCall(v_21)) && (!(((LitInt(0) < v_21) && _module.__default.P(v_21))) ==> _module.__default.P#canCall(v_22))) && ((((LitInt(0) < v_21) && _module.__default.P(v_21)) || _module.__default.P(v_22)) ==> _module.__default.F#canCall(v_21))) && ((((LitInt(0) < v_21) && _module.__default.P(v_21)) || _module.__default.P(v_22)) ==> _module.__default.P#canCall(_module.__default.F(v_21)))) && (((((LitInt(0) < v_21) && _module.__default.P(v_21)) || _module.__default.P(v_22)) && !(_module.__default.P(_module.__default.F(v_21)))) ==> _module.__default.F#canCall(v_22))) && (((((LitInt(0) < v_21) && _module.__default.P(v_21)) || _module.__default.P(v_22)) && !(_module.__default.P(_module.__default.F(v_21)))) ==> _module.__default.P#canCall(_module.__default.F(v_22)))) && (((((LitInt(0) < v_21) && _module.__default.P(v_21)) || _module.__default.P(v_22)) && (_module.__default.P(_module.__default.F(v_21)) || _module.__default.P(_module.__default.F(v_22)))) ==> _module.__default.P#canCall((v_21 + v_22)))) && (_module.__default.Mixed(v_21, v_22) == (((((LitInt(0) < v_21) && _module.__default.P(v_21)) || _module.__default.P(v_22)) && (_module.__default.P(_module.__default.F(v_21)) || _module.__default.P(_module.__default.F(v_22)))) ==> _module.__default.P((v_21 + v_22)))))));
function _module.__default.RightNested(v_23: int, v_24: int): bool;
function _module.__default.RightNested#canCall(v_23: int, v_24: int): bool;
function _module.__default.RightNested#requires(v_23: int, v_24: int): bool;
axiom (forall v_23: int, v_24: int :: { _module.__default.RightNested#requires(v_23, v_24) } (_module.__default.RightNested#requires(v_23, v_24) == true));
axiom (forall v_23: int, v_24: int :: { _module.__default.RightNested#requires(v_23, v_24) } (_module.__default.RightNested#requires(v_23, v_24) ==> _module.__default.RightNested#canCall(v_23, v_24)));
axiom (forall v_23: int, v_24: int :: { _module.__default.RightNested(v_23, v_24) } _module.__default.RightNested#canCall(v_23, v_24));
axiom (forall v_23: int, v_24: int :: { _module.__default.RightNested(v_23, v_24) } (_module.__default.RightNested#canCall(v_23, v_24) ==> ((((((((LitInt(0) < v_23) ==> _module.__default.P#canCall(v_23)) && (((LitInt(0) < v_23) && _module.__default.P(v_23)) ==> _module.__default.P#canCall(v_24))) && ((((LitInt(0) < v_23) && _module.__default.P(v_23)) && !(_module.__default.P(v_24))) ==> _module.__default.F#canCall(v_23))) && ((((LitInt(0) < v_23) && _module.__default.P(v_23)) && !(_module.__default.P(v_24))) ==> _module.__default.P#canCall(_module.__default.F(v_23)))) && (((LitInt(0) < v_23) && (_module.__default.P(v_23) && (_module.__default.P(v_24) || _module.__default.P(_module.__default.F(v_23))))) ==> _module.__default.P#canCall((v_23 + v_24)))) && ((((LitInt(0) < v_23) && (_module.__default.P(v_23) && (_module.__default.P(v_24) || _module.__default.P(_module.__default.F(v_23))))) && _module.__default.P((v_23 + v_24))) ==> _module.__default.P#canCall((v_23 - v_24)))) && (_module.__default.RightNested(v_23, v_24) == ((((LitInt(0) < v_23) && (_module.__default.P(v_23) && (_module.__default.P(v_24) || _module.__default.P(_module.__default.F(v_23))))) && _module.__default.P((v_23 + v_24))) && _module.__default.P((v_23 - v_24)))))));
function _module.__default.Literals(v_25: int, v_26: int): bool;
function _module.__default.Literals#canCall(v_25: int, v_26: int): bool;
function _module.__default.Literals#requires(v_25: int, v_26: int): bool;
axiom (forall v_25: int, v_26: int :: { _module.__default.Literals#requires(v_25, v_26) } (_module.__default.Literals#requires(v_25, v_26) == true));
axiom (forall v_25: int, v_26: int :: { _module.__default.Literals#requires(v_25, v_26) } (_module.__default.Literals#requires(v_25, v_26) ==> _module.__default.Literals#canCall(v_25, v_26)));
axiom (forall v_25: int, v_26: int :: { _module.__default.Literals(v_25, v_26) } _module.__default.Literals#canCall(v_25, v_26));
axiom (forall v_25: int, v_26: int :: { _module.__default.Literals(v_25, v_26) } (_module.__default.Literals#canCall(v_25, v_26) ==> (((((((_module.__default.P#canCall(v_25) && (_module.__default.P(v_25) ==> _module.__default.P#canCall(v_26))) && (!((_module.__default.P(v_25) && _module.__default.P(v_26))) ==> _module.__default.F#canCall(v_25))) && (!((_module.__default.P(v_25) && _module.__default.P(v_26))) ==> _module.__default.P#canCall(_module.__default.F(v_25)))) && ((!(((_module.__default.P(v_25) && _module.__default.P(v_26)) || _module.__default.P(_module.__default.F(v_25)))) && !(false)) ==> _module.__default.F#canCall(v_26))) && ((!(((_module.__default.P(v_25) && _module.__default.P(v_26)) || _module.__default.P(_module.__default.F(v_25)))) && !(false)) ==> _module.__default.P#canCall(_module.__default.F(v_26)))) && (!((((_module.__default.P(v_25) && _module.__default.P(v_26)) || _module.__default.P(_module.__default.F(v_25))) || _module.__default.P(_module.__default.F(v_26)))) ==> _module.__default.P#canCall((v_25 + v_26)))) && (_module.__default.Literals(v_25, v_26) == ((((_module.__default.P(v_25) && _module.__default.P(v_26)) || _module.__default.P(_module.__default.F(v_25))) || _module.__default.P(_module.__default.F(v_26))) || _module.__default.P((v_25 + v_26)))))));
function _module.__default.LiteralImplies(v_27: int, v_28: int): bool;
function _module.__default.LiteralImplies#canCall(v_27: int, v_28: int): bool;
function _module.__default.LiteralImplies#requires(v_27: int, v_28: int): bool;
axiom (forall v_27: int, v_28: int :: { _module.__default.LiteralImplies#requires(v_27, v_28) } (_module.__default.LiteralImplies#requires(v_27, v_28) == true));
axiom (forall v_27: int, v_28: int :: { _module.__default.LiteralImplies#requires(v_27, v_28) } (_module.__default.LiteralImplies#requires(v_27, v_28) ==> _module.__default.LiteralImplies#canCall(v_27, v_28)));
axiom (forall v_27: int, v_28: int :: { _module.__default.LiteralImplies(v_27, v_28) } _module.__default.LiteralImplies#canCall(v_27, v_28));
axiom (forall v_27: int, v_28: int :: { _module.__default.LiteralImplies(v_27, v_28) } (_module.__default.LiteralImplies#canCall(v_27, v_28) ==> ((((((_module.__default.P#canCall(v_27) && (_module.__default.P(v_27) ==> _module.__default.P#canCall(v_28))) && ((_module.__default.P(v_27) ==> _module.__default.P(v_28)) ==> _module.__default.F#canCall(v_27))) && ((_module.__default.P(v_27) ==> _module.__default.P(v_28)) ==> _module.__default.P#canCall(_module.__default.F(v_27)))) && (((_module.__default.P(v_27) ==> _module.__default.P(v_28)) && _module.__default.P(_module.__default.F(v_27))) ==> _module.__default.F#canCall(v_28))) && (((_module.__default.P(v_27) ==> _module.__default.P(v_28)) && _module.__default.P(_module.__default.F(v_27))) ==> _module.__default.P#canCall(_module.__default.F(v_28)))) && (_module.__default.LiteralImplies(v_27, v_28) == (((_module.__default.P(v_27) ==> _module.__default.P(v_28)) && _module.__default.P(_module.__default.F(v_27))) && _module.__default.P(_module.__default.F(v_28)))))));
function _module.__default.Negated(v_29: int, v_30: int): bool;
function _module.__default.Negated#canCall(v_29: int, v_30: int): bool;
function _module.__default.Negated#requires(v_29: int, v_30: int): bool;
axiom (forall v_29: int, v_30: int :: { _module.__default.Negated#requires(v_29, v_30) } (_module.__default.Negated#requires(v_29, v_30) == true));
axiom (forall v_29: int, v_30: int :: { _module.__default.Negated#requires(v_29, v_30) } (_module.__default.Negated#requires(v_29, v_30) ==> _module.__default.Negated#canCall(v_29, v_30)));
axiom (forall v_29: int, v_30: int :: { _module.__default.Negated(v_29, v_30) } _module.__default.Negated#canCall(v_29, v_30));
axiom (forall v_29: int, v_30: int :: { _module.__default.Negated(v_29, v_30) } (_module.__default.Negated#canCall(v_29, v_30) ==> ((((((_module.__default.P#canCall(v_29) && (!(!(_module.__default.P(v_29))) ==> _module.__default.P#canCall(v_30))) && (!(((!(_module.__default.P(v_29)) || !(_module.__default.P(v_30))) || !((v_30 < v_29)))) ==> _module.__default.F#canCall(v_29))) && (!(((!(_module.__default.P(v_29)) || !(_module.__default.P(v_30))) || !((v_30 < v_29)))) ==> _module.__default.P#canCall(_module.__default.F(v_29)))) && (!((((!(_module.__default.P(v_29)) || !(_module.__default.P(v_30))) || !((v_30 < v_29))) || !(_module.__default.P(_module.__default.F(v_29))))) ==> _module.__default.F#canCall(v_30))) && (!((((!(_module.__default.P(v_29)) || !(_module.__default.P(v_30))) || !((v_30 < v_29))) || !(_module.__default.P(_module.__default.F(v_29))))) ==> _module.__default.P#canCall(_module.__default.F(v_30)))) && (_module.__default.Negated(v_29, v_30) == ((((!(_module.__default.P(v_29)) || !(_module.__default.P(v_30))) || !((v_30 < v_29))) || !(_module.__default.P(_module.__default.F(v_29)))) || _module.__default.P(_module.__default.F(v_30)))))));
function _module.__default.Generic(v_31: int, v_32: int, v_33: Seq): bool;
function _module.__default.Generic#canCall(v_31: int, v_32: int, v_33: Seq): bool;
function _module.__default.Generic#requires(v_31: int, v_32: int, v_33: Seq): bool;
axiom (forall v_31: int, v_32: int, v_33: Seq :: { _module.__default.Generic#requires(v_31, v_32, v_33) } (_module.__default.Generic#requires(v_31, v_32, v_33) == true));
axiom (forall v_31: int, v_32: int, v_33: Seq :: { _module.__default.Generic#requires(v_31, v_32, v_33) } (_module.__default.Generic#requires(v_31, v_32, v_33) ==> _module.__default.Generic#canCall(v_31, v_32, v_33)));
axiom (forall v_31: int, v_32: int, v_33: Seq :: { _module.__default.Generic(v_31, v_32, v_33) } _module.__default.Generic#canCall(v_31, v_32, v_33));
axiom (forall v_31: int, v_32: int, v_33: Seq :: { _module.__default.Generic(v_31, v_32, v_33) } (_module.__default.Generic#canCall(v_31, v_32, v_33) ==> ((((_module.__default.Same#canCall(1, Box_Int(v_31), Box_Int(v_32)) && (_module.__default.Same(1, Box_Int(v_31), Box_Int(v_32)) ==> _module.__default.Same#canCall($T_Seq(1), Box_Seq(v_33), Box_Seq(Seq#Build(Seq#Empty(), Box_Int(v_31)))))) && ((_module.__default.Same(1, Box_Int(v_31), Box_Int(v_32)) && _module.__default.Same($T_Seq(1), Box_Seq(v_33), Box_Seq(Seq#Build(Seq#Empty(), Box_Int(v_31))))) ==> _module.__default.Same#canCall(2, Box_Bool(true), Box_Bool((v_32 < v_31))))) && (((_module.__default.Same(1, Box_Int(v_31), Box_Int(v_32)) && _module.__default.Same($T_Seq(1), Box_Seq(v_33), Box_Seq(Seq#Build(Seq#Empty(), Box_Int(v_31))))) && _module.__default.Same(2, Box_Bool(true), Box_Bool((v_32 < v_31)))) ==> _module.__default.P#canCall(v_31))) && (_module.__default.Generic(v_31, v_32, v_33) == (((_module.__default.Same(1, Box_Int(v_31), Box_Int(v_32)) && _module.__default.Same($T_Seq(1), Box_Seq(v_33), Box_Seq(Seq#Build(Seq#Empty(), Box_Int(v_31))))) && _module.__default.Same(2, Box_Bool(true), Box_Bool((v_32 < v_31)))) && _module.__default.P(v_31))))));
function _module.__default.CompFirst(v_34: int, v_35: int): bool;
function _module.__default.CompFirst#canCall(v_34: int, v_35: int): bool;
function _module.__default.CompFirst#requires(v_34: int, v_35: int): bool;
axiom (forall v_34: int, v_35: int :: { _module.__default.CompFirst#requires(v_34, v_35) } (_module.__default.CompFirst#requires(v_34, v_35) == true));
axiom (forall v_34: int, v_35: int :: { _module.__default.CompFirst#requires(v_34, v_35) } (_module.__default.CompFirst#requires(v_34, v_35) ==> _module.__default.CompFirst#canCall(v_34, v_35)));
axiom (forall v_34: int, v_35: int :: { _module.__default.CompFirst(v_34, v_35) } _module.__default.CompFirst#canCall(v_34, v_35));
function Comp_0(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_0(cc_0)[cx] } (Comp_0(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
function Comp_1(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_1(cc_0)[cx] } (Comp_1(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
function Comp_2(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_2(cc_0)[cx] } (Comp_2(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
function Comp_3(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_3(cc_0)[cx] } (Comp_3(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
axiom (forall v_34: int, v_35: int :: { _module.__default.CompFirst(v_34, v_35) } (_module.__default.CompFirst#canCall(v_34, v_35) ==> ((((((LitInt(0) < Set#Card(Comp_0(v_34))) ==> _module.__default.P#canCall(v_34)) && (((LitInt(0) < Set#Card(Comp_1(v_34))) && _module.__default.P(v_34)) ==> _module.__default.P#canCall(v_35))) && ((((LitInt(0) < Set#Card(Comp_2(v_34))) && _module.__default.P(v_34)) && _module.__default.P(v_35)) ==> _module.__default.F#canCall(v_34))) && ((((LitInt(0) < Set#Card(Comp_2(v_34))) && _module.__default.P(v_34)) && _module.__default.P(v_35)) ==> _module.__default.P#canCall(_module.__default.F(v_34)))) && (_module.__default.CompFirst(v_34, v_35) == ((((LitInt(0) < Set#Card(Comp_3(v_34))) && _module.__default.P(v_34)) && _module.__default.P(v_35)) && _module.__default.P(_module.__default.F(v_34)))))));
function Comp_4(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_4(cc_0)[cx] } (Comp_4(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
function Comp_5(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_5(cc_0)[cx] } (Comp_5(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
function Comp_6(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_6(cc_0)[cx] } (Comp_6(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
function Comp_7(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_7(cc_0)[cx] } (Comp_7(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
function _module.__default.CompMiddle(v_36: int, v_37: int): bool;
function _module.__default.CompMiddle#canCall(v_36: int, v_37: int): bool;
function _module.__default.CompMiddle#requires(v_36: int, v_37: int): bool;
axiom (forall v_36: int, v_37: int :: { _module.__default.CompMiddle#requires(v_36, v_37) } (_module.__default.CompMiddle#requires(v_36, v_37) == true));
axiom (forall v_36: int, v_37: int :: { _module.__default.CompMiddle#requires(v_36, v_37) } (_module.__default.CompMiddle#requires(v_36, v_37) ==> _module.__default.CompMiddle#canCall(v_36, v_37)));
axiom (forall v_36: int, v_37: int :: { _module.__default.CompMiddle(v_36, v_37) } _module.__default.CompMiddle#canCall(v_36, v_37));
const Comp_8: [Box]bool;
axiom (forall cx: Box :: { Comp_8[cx] } (Comp_8[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && _module.__default.P(Unbox_Int(cx)))));
const Comp_9: [Box]bool;
axiom (forall cx: Box :: { Comp_9[cx] } (Comp_9[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && _module.__default.P(Unbox_Int(cx)))));
const Comp_10: [Box]bool;
axiom (forall cx: Box :: { Comp_10[cx] } (Comp_10[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && _module.__default.P(Unbox_Int(cx)))));
const Comp_11: [Box]bool;
axiom (forall cx: Box :: { Comp_11[cx] } (Comp_11[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && _module.__default.P(Unbox_Int(cx)))));
axiom (forall v_36: int, v_37: int :: { _module.__default.CompMiddle(v_36, v_37) } (_module.__default.CompMiddle#canCall(v_36, v_37) ==> ((((((_module.__default.P#canCall(v_36) && (((_module.__default.P(v_36) && (v_37 < v_36)) && (LitInt(0) < Set#Card(Comp_8))) ==> _module.__default.P#canCall(v_37))) && ((((_module.__default.P(v_36) && (v_37 < v_36)) && (LitInt(0) < Set#Card(Comp_9))) && _module.__default.P(v_37)) ==> _module.__default.F#canCall(v_36))) && ((((_module.__default.P(v_36) && (v_37 < v_36)) && (LitInt(0) < Set#Card(Comp_9))) && _module.__default.P(v_37)) ==> _module.__default.P#canCall(_module.__default.F(v_36)))) && (((((_module.__default.P(v_36) && (v_37 < v_36)) && (LitInt(0) < Set#Card(Comp_10))) && _module.__default.P(v_37)) && _module.__default.P(_module.__default.F(v_36))) ==> _module.__default.F#canCall(v_37))) && (((((_module.__default.P(v_36) && (v_37 < v_36)) && (LitInt(0) < Set#Card(Comp_10))) && _module.__default.P(v_37)) && _module.__default.P(_module.__default.F(v_36))) ==> _module.__default.P#canCall(_module.__default.F(v_37)))) && (_module.__default.CompMiddle(v_36, v_37) == (((((_module.__default.P(v_36) && (v_37 < v_36)) && (LitInt(0) < Set#Card(Comp_11))) && _module.__default.P(v_37)) && _module.__default.P(_module.__default.F(v_36))) && _module.__default.P(_module.__default.F(v_37)))))));
const Comp_12: [Box]bool;
axiom (forall cx: Box :: { Comp_12[cx] } (Comp_12[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && _module.__default.P(Unbox_Int(cx)))));
const Comp_13: [Box]bool;
axiom (forall cx: Box :: { Comp_13[cx] } (Comp_13[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && _module.__default.P(Unbox_Int(cx)))));
const Comp_14: [Box]bool;
axiom (forall cx: Box :: { Comp_14[cx] } (Comp_14[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && _module.__default.P(Unbox_Int(cx)))));
const Comp_15: [Box]bool;
axiom (forall cx: Box :: { Comp_15[cx] } (Comp_15[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && _module.__default.P(Unbox_Int(cx)))));
function _module.__default.CompMiddleOr(v_38: int, v_39: int): bool;
function _module.__default.CompMiddleOr#canCall(v_38: int, v_39: int): bool;
function _module.__default.CompMiddleOr#requires(v_38: int, v_39: int): bool;
axiom (forall v_38: int, v_39: int :: { _module.__default.CompMiddleOr#requires(v_38, v_39) } (_module.__default.CompMiddleOr#requires(v_38, v_39) == true));
axiom (forall v_38: int, v_39: int :: { _module.__default.CompMiddleOr#requires(v_38, v_39) } (_module.__default.CompMiddleOr#requires(v_38, v_39) ==> _module.__default.CompMiddleOr#canCall(v_38, v_39)));
axiom (forall v_38: int, v_39: int :: { _module.__default.CompMiddleOr(v_38, v_39) } _module.__default.CompMiddleOr#canCall(v_38, v_39));
function Comp_16(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_16(cc_0)[cx] } (Comp_16(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
function Comp_17(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_17(cc_0)[cx] } (Comp_17(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
function Comp_18(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_18(cc_0)[cx] } (Comp_18(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
axiom (forall v_38: int, v_39: int :: { _module.__default.CompMiddleOr(v_38, v_39) } (_module.__default.CompMiddleOr#canCall(v_38, v_39) ==> ((((_module.__default.P#canCall(v_38) && (!(((_module.__default.P(v_38) || (v_39 < v_38)) || (LitInt(0) < Set#Card(Comp_16(v_39))))) ==> _module.__default.P#canCall(v_39))) && (!((((_module.__default.P(v_38) || (v_39 < v_38)) || (LitInt(0) < Set#Card(Comp_17(v_39)))) || _module.__default.P(v_39))) ==> _module.__default.F#canCall(v_38))) && (!((((_module.__default.P(v_38) || (v_39 < v_38)) || (LitInt(0) < Set#Card(Comp_17(v_39)))) || _module.__default.P(v_39))) ==> _module.__default.P#canCall(_module.__default.F(v_38)))) && (_module.__default.CompMiddleOr(v_38, v_39) == ((((_module.__default.P(v_38) || (v_39 < v_38)) || (LitInt(0) < Set#Card(Comp_18(v_39)))) || _module.__default.P(v_39)) || _module.__default.P(_module.__default.F(v_38)))))));
function Comp_19(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_19(cc_0)[cx] } (Comp_19(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
function Comp_20(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_20(cc_0)[cx] } (Comp_20(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
function Comp_21(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_21(cc_0)[cx] } (Comp_21(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
function _module.__default.CompImplies(v_40: int, v_41: int): bool;
function _module.__default.CompImplies#canCall(v_40: int, v_41: int): bool;
function _module.__default.CompImplies#requires(v_40: int, v_41: int): bool;
axiom (forall v_40: int, v_41: int :: { _module.__default.CompImplies#requires(v_40, v_41) } (_module.__default.CompImplies#requires(v_40, v_41) == true));
axiom (forall v_40: int, v_41: int :: { _module.__default.CompImplies#requires(v_40, v_41) } (_module.__default.CompImplies#requires(v_40, v_41) ==> _module.__default.CompImplies#canCall(v_40, v_41)));
axiom (forall v_40: int, v_41: int :: { _module.__default.CompImplies(v_40, v_41) } _module.__default.CompImplies#canCall(v_40, v_41));
function Comp_22(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_22(cc_0)[cx] } (Comp_22(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
function Comp_23(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_23(cc_0)[cx] } (Comp_23(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
function Comp_24(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_24(cc_0)[cx] } (Comp_24(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
function Comp_25(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_25(cc_0)[cx] } (Comp_25(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
axiom (forall v_40: int, v_41: int :: { _module.__default.CompImplies(v_40, v_41) } (_module.__default.CompImplies#canCall(v_40, v_41) ==> ((((((LitInt(0) < Set#Card(Comp_22(v_41))) ==> _module.__default.P#canCall(v_40)) && (((LitInt(0) < Set#Card(Comp_23(v_41))) ==> _module.__default.P(v_40)) ==> _module.__default.P#canCall(v_41))) && ((((LitInt(0) < Set#Card(Comp_24(v_41))) ==> _module.__default.P(v_40)) ==> _module.__default.P(v_41)) ==> _module.__default.F#canCall(v_40))) && ((((LitInt(0) < Set#Card(Comp_24(v_41))) ==> _module.__default.P(v_40)) ==> _module.__default.P(v_41)) ==> _module.__default.P#canCall(_module.__default.F(v_40)))) && (_module.__default.CompImplies(v_40, v_41) == ((((LitInt(0) < Set#Card(Comp_25(v_41))) ==> _module.__default.P(v_40)) ==> _module.__default.P(v_41)) ==> _module.__default.P(_module.__default.F(v_40)))))));
function Comp_26(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_26(cc_0)[cx] } (Comp_26(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
function Comp_27(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_27(cc_0)[cx] } (Comp_27(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
function Comp_28(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_28(cc_0)[cx] } (Comp_28(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
function Comp_29(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_29(cc_0)[cx] } (Comp_29(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
function _module.__default.CompLast(v_42: int, v_43: int): bool;
function _module.__default.CompLast#canCall(v_42: int, v_43: int): bool;
function _module.__default.CompLast#requires(v_42: int, v_43: int): bool;
axiom (forall v_42: int, v_43: int :: { _module.__default.CompLast#requires(v_42, v_43) } (_module.__default.CompLast#requires(v_42, v_43) == true));
axiom (forall v_42: int, v_43: int :: { _module.__default.CompLast#requires(v_42, v_43) } (_module.__default.CompLast#requires(v_42, v_43) ==> _module.__default.CompLast#canCall(v_42, v_43)));
axiom (forall v_42: int, v_43: int :: { _module.__default.CompLast(v_42, v_43) } _module.__default.CompLast#canCall(v_42, v_43));
function Comp_30(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_30(cc_0)[cx] } (Comp_30(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
axiom (forall v_42: int, v_43: int :: { _module.__default.CompLast(v_42, v_43) } (_module.__default.CompLast#canCall(v_42, v_43) ==> ((_module.__default.P#canCall(v_42) && (_module.__default.P(v_42) ==> _module.__default.P#canCall(v_43))) && (_module.__default.CompLast(v_42, v_43) == ((_module.__default.P(v_42) && _module.__default.P(v_43)) && (LitInt(0) < Set#Card(Comp_30(v_42))))))));
function Comp_31(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_31(cc_0)[cx] } (Comp_31(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
function _module.__default.TwoComps(v_44: int, v_45: int): bool;
function _module.__default.TwoComps#canCall(v_44: int, v_45: int): bool;
function _module.__default.TwoComps#requires(v_44: int, v_45: int): bool;
axiom (forall v_44: int, v_45: int :: { _module.__default.TwoComps#requires(v_44, v_45) } (_module.__default.TwoComps#requires(v_44, v_45) == true));
axiom (forall v_44: int, v_45: int :: { _module.__default.TwoComps#requires(v_44, v_45) } (_module.__default.TwoComps#requires(v_44, v_45) ==> _module.__default.TwoComps#canCall(v_44, v_45)));
axiom (forall v_44: int, v_45: int :: { _module.__default.TwoComps(v_44, v_45) } _module.__default.TwoComps#canCall(v_44, v_45));
function Comp_32(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_32(cc_0)[cx] } (Comp_32(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
function Comp_33(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_33(cc_0)[cx] } (Comp_33(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
function Comp_34(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_34(cc_0)[cx] } (Comp_34(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
function Comp_35(cc_0: int): Map;
axiom (forall cc_0: int :: { Comp_35(cc_0) } $IsMap(Comp_35(cc_0)));
axiom (forall cc_0: int, cx: Box :: { Map#Domain(Comp_35(cc_0))[cx] } (Map#Domain(Comp_35(cc_0))[cx] <==> ((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10)))));
axiom (forall cc_0: int, cx: Box :: { Map#Elements(Comp_35(cc_0))[cx] } (Map#Domain(Comp_35(cc_0))[cx] ==> (Map#Elements(Comp_35(cc_0))[cx] == Box_Int((Unbox_Int(cx) + cc_0)))));
function Comp_36(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_36(cc_0)[cx] } (Comp_36(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
function Comp_37(cc_0: int): Map;
axiom (forall cc_0: int :: { Comp_37(cc_0) } $IsMap(Comp_37(cc_0)));
axiom (forall cc_0: int, cx: Box :: { Map#Domain(Comp_37(cc_0))[cx] } (Map#Domain(Comp_37(cc_0))[cx] <==> ((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10)))));
axiom (forall cc_0: int, cx: Box :: { Map#Elements(Comp_37(cc_0))[cx] } (Map#Domain(Comp_37(cc_0))[cx] ==> (Map#Elements(Comp_37(cc_0))[cx] == Box_Int((Unbox_Int(cx) + cc_0)))));
function Comp_38(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_38(cc_0)[cx] } (Comp_38(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
function Comp_39(cc_0: int): Map;
axiom (forall cc_0: int :: { Comp_39(cc_0) } $IsMap(Comp_39(cc_0)));
axiom (forall cc_0: int, cx: Box :: { Map#Domain(Comp_39(cc_0))[cx] } (Map#Domain(Comp_39(cc_0))[cx] <==> ((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10)))));
axiom (forall cc_0: int, cx: Box :: { Map#Elements(Comp_39(cc_0))[cx] } (Map#Domain(Comp_39(cc_0))[cx] ==> (Map#Elements(Comp_39(cc_0))[cx] == Box_Int((Unbox_Int(cx) + cc_0)))));
axiom (forall v_44: int, v_45: int :: { _module.__default.TwoComps(v_44, v_45) } (_module.__default.TwoComps#canCall(v_44, v_45) ==> ((((((LitInt(0) < Set#Card(Comp_32(v_44))) ==> _module.__default.P#canCall(v_44)) && ((((LitInt(0) < Set#Card(Comp_34(v_44))) && _module.__default.P(v_44)) && (LitInt(0) < Unbox_Int(Map#Elements(Comp_35(v_45))[Box_Int(LitInt(3))]))) ==> _module.__default.P#canCall(v_45))) && (((((LitInt(0) < Set#Card(Comp_36(v_44))) && _module.__default.P(v_44)) && (LitInt(0) < Unbox_Int(Map#Elements(Comp_37(v_45))[Box_Int(LitInt(3))]))) && _module.__default.P(v_45)) ==> _module.__default.F#canCall(v_44))) && (((((LitInt(0) < Set#Card(Comp_36(v_44))) && _module.__default.P(v_44)) && (LitInt(0) < Unbox_Int(Map#Elements(Comp_37(v_45))[Box_Int(LitInt(3))]))) && _module.__default.P(v_45)) ==> _module.__default.P#canCall(_module.__default.F(v_44)))) && (_module.__default.TwoComps(v_44, v_45) == (((((LitInt(0) < Set#Card(Comp_38(v_44))) && _module.__default.P(v_44)) && (LitInt(0) < Unbox_Int(Map#Elements(Comp_39(v_45))[Box_Int(LitInt(3))]))) && _module.__default.P(v_45)) && _module.__default.P(_module.__default.F(v_44)))))));
function Comp_40(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_40(cc_0)[cx] } (Comp_40(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
function Comp_41(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_41(cc_0)[cx] } (Comp_41(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
function Comp_42(cc_0: int): Map;
axiom (forall cc_0: int :: { Comp_42(cc_0) } $IsMap(Comp_42(cc_0)));
axiom (forall cc_0: int, cx: Box :: { Map#Domain(Comp_42(cc_0))[cx] } (Map#Domain(Comp_42(cc_0))[cx] <==> ((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10)))));
axiom (forall cc_0: int, cx: Box :: { Map#Elements(Comp_42(cc_0))[cx] } (Map#Domain(Comp_42(cc_0))[cx] ==> (Map#Elements(Comp_42(cc_0))[cx] == Box_Int((Unbox_Int(cx) + cc_0)))));
function Comp_43(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_43(cc_0)[cx] } (Comp_43(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
function Comp_44(cc_0: int): Map;
axiom (forall cc_0: int :: { Comp_44(cc_0) } $IsMap(Comp_44(cc_0)));
axiom (forall cc_0: int, cx: Box :: { Map#Domain(Comp_44(cc_0))[cx] } (Map#Domain(Comp_44(cc_0))[cx] <==> ((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10)))));
axiom (forall cc_0: int, cx: Box :: { Map#Elements(Comp_44(cc_0))[cx] } (Map#Domain(Comp_44(cc_0))[cx] ==> (Map#Elements(Comp_44(cc_0))[cx] == Box_Int((Unbox_Int(cx) + cc_0)))));
function Comp_45(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_45(cc_0)[cx] } (Comp_45(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
function Comp_46(cc_0: int): Map;
axiom (forall cc_0: int :: { Comp_46(cc_0) } $IsMap(Comp_46(cc_0)));
axiom (forall cc_0: int, cx: Box :: { Map#Domain(Comp_46(cc_0))[cx] } (Map#Domain(Comp_46(cc_0))[cx] <==> ((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10)))));
axiom (forall cc_0: int, cx: Box :: { Map#Elements(Comp_46(cc_0))[cx] } (Map#Domain(Comp_46(cc_0))[cx] ==> (Map#Elements(Comp_46(cc_0))[cx] == Box_Int((Unbox_Int(cx) + cc_0)))));
function Comp_47(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_47(cc_0)[cx] } (Comp_47(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
function Comp_48(cc_0: int): Map;
axiom (forall cc_0: int :: { Comp_48(cc_0) } $IsMap(Comp_48(cc_0)));
axiom (forall cc_0: int, cx: Box :: { Map#Domain(Comp_48(cc_0))[cx] } (Map#Domain(Comp_48(cc_0))[cx] <==> ((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10)))));
axiom (forall cc_0: int, cx: Box :: { Map#Elements(Comp_48(cc_0))[cx] } (Map#Domain(Comp_48(cc_0))[cx] ==> (Map#Elements(Comp_48(cc_0))[cx] == Box_Int((Unbox_Int(cx) + cc_0)))));
function _module.__default.SeqComp(v_46: int, v_47: int): bool;
function _module.__default.SeqComp#canCall(v_46: int, v_47: int): bool;
function _module.__default.SeqComp#requires(v_46: int, v_47: int): bool;
axiom (forall v_46: int, v_47: int :: { _module.__default.SeqComp#requires(v_46, v_47) } (_module.__default.SeqComp#requires(v_46, v_47) == true));
axiom (forall v_46: int, v_47: int :: { _module.__default.SeqComp#requires(v_46, v_47) } (_module.__default.SeqComp#requires(v_46, v_47) ==> _module.__default.SeqComp#canCall(v_46, v_47)));
axiom (forall v_46: int, v_47: int :: { _module.__default.SeqComp(v_46, v_47) } _module.__default.SeqComp#canCall(v_46, v_47));
function SeqGen_49(n_len: int, sc_0: int): Seq;
axiom (forall n_len: int, sc_0: int :: { Seq#Length(SeqGen_49(n_len, sc_0)) } ((0 <= n_len) ==> (Seq#Length(SeqGen_49(n_len, sc_0)) == n_len)));
axiom (forall n_len: int, sc_0: int, idx_i: int :: { Seq#Index(SeqGen_49(n_len, sc_0), idx_i) } (((0 <= idx_i) && (idx_i < n_len)) ==> (Seq#Index(SeqGen_49(n_len, sc_0), idx_i) == Box_Int((idx_i + sc_0)))));
axiom (forall v_46: int, v_47: int :: { _module.__default.SeqComp(v_46, v_47) } (_module.__default.SeqComp#canCall(v_46, v_47) ==> ((((_module.__default.P#canCall(v_46) && ((_module.__default.P(v_46) && (LitInt(0) < Unbox_Int(Seq#Index(SeqGen_49(LitInt(5), v_46), LitInt(2))))) ==> _module.__default.P#canCall(v_47))) && (((_module.__default.P(v_46) && (LitInt(0) < Unbox_Int(Seq#Index(SeqGen_49(LitInt(5), v_46), LitInt(2))))) && _module.__default.P(v_47)) ==> _module.__default.F#canCall(v_46))) && (((_module.__default.P(v_46) && (LitInt(0) < Unbox_Int(Seq#Index(SeqGen_49(LitInt(5), v_46), LitInt(2))))) && _module.__default.P(v_47)) ==> _module.__default.P#canCall(_module.__default.F(v_46)))) && (_module.__default.SeqComp(v_46, v_47) == (((_module.__default.P(v_46) && (LitInt(0) < Unbox_Int(Seq#Index(SeqGen_49(LitInt(5), v_46), LitInt(2))))) && _module.__default.P(v_47)) && _module.__default.P(_module.__default.F(v_46)))))));
function LambdaHandle_50(c_0: int): HandleType;
axiom (forall c_0: int, la_0: Box :: { Apply#1(LambdaHandle_50(c_0), la_0) } (Apply#1(LambdaHandle_50(c_0), la_0) == Box_Int((Unbox_Int(la_0) + c_0))));
function Requires#1(h: HandleType, a0: Box): bool;
axiom (forall c_0: int, la_0: Box :: { Requires#1(LambdaHandle_50(c_0), la_0) } Requires#1(LambdaHandle_50(c_0), la_0));
function Reads#1(h: HandleType, a0: Box): [Box]bool;
axiom (forall c_0: int, la_0: Box :: { Reads#1(LambdaHandle_50(c_0), la_0) } (Reads#1(LambdaHandle_50(c_0), la_0) == Set#Empty()));
function _module.__default.LambdaMiddle(v_48: int, v_49: int): bool;
function _module.__default.LambdaMiddle#canCall(v_48: int, v_49: int): bool;
function _module.__default.LambdaMiddle#requires(v_48: int, v_49: int): bool;
axiom (forall v_48: int, v_49: int :: { _module.__default.LambdaMiddle#requires(v_48, v_49) } (_module.__default.LambdaMiddle#requires(v_48, v_49) == true));
axiom (forall v_48: int, v_49: int :: { _module.__default.LambdaMiddle#requires(v_48, v_49) } (_module.__default.LambdaMiddle#requires(v_48, v_49) ==> _module.__default.LambdaMiddle#canCall(v_48, v_49)));
axiom (forall v_48: int, v_49: int :: { _module.__default.LambdaMiddle(v_48, v_49) } _module.__default.LambdaMiddle#canCall(v_48, v_49));
function LambdaHandle_51(c_0: int): HandleType;
axiom (forall c_0: int, la_0: Box :: { Apply#1(LambdaHandle_51(c_0), la_0) } (Apply#1(LambdaHandle_51(c_0), la_0) == Box_Int(Mul(Unbox_Int(la_0), c_0))));
axiom (forall c_0: int, la_0: Box :: { Requires#1(LambdaHandle_51(c_0), la_0) } Requires#1(LambdaHandle_51(c_0), la_0));
axiom (forall c_0: int, la_0: Box :: { Reads#1(LambdaHandle_51(c_0), la_0) } (Reads#1(LambdaHandle_51(c_0), la_0) == Set#Empty()));
axiom (forall v_48: int, v_49: int :: { _module.__default.LambdaMiddle(v_48, v_49) } (_module.__default.LambdaMiddle#canCall(v_48, v_49) ==> ((((_module.__default.P#canCall(v_48) && ((_module.__default.P(v_48) && (LitInt(0) < Unbox_Int(Apply#1(LambdaHandle_51(v_48), Box_Int(LitInt(3)))))) ==> _module.__default.P#canCall(v_49))) && (((_module.__default.P(v_48) && (LitInt(0) < Unbox_Int(Apply#1(LambdaHandle_51(v_48), Box_Int(LitInt(3)))))) && _module.__default.P(v_49)) ==> _module.__default.F#canCall(v_48))) && (((_module.__default.P(v_48) && (LitInt(0) < Unbox_Int(Apply#1(LambdaHandle_51(v_48), Box_Int(LitInt(3)))))) && _module.__default.P(v_49)) ==> _module.__default.P#canCall(_module.__default.F(v_48)))) && (_module.__default.LambdaMiddle(v_48, v_49) == (((_module.__default.P(v_48) && (LitInt(0) < Unbox_Int(Apply#1(LambdaHandle_51(v_48), Box_Int(LitInt(3)))))) && _module.__default.P(v_49)) && _module.__default.P(_module.__default.F(v_48)))))));
function _module.__default.StringMiddle(v_50: Seq, v_51: int, v_52: int): bool;
function _module.__default.StringMiddle#canCall(v_50: Seq, v_51: int, v_52: int): bool;
function _module.__default.StringMiddle#requires(v_50: Seq, v_51: int, v_52: int): bool;
axiom (forall v_50: Seq, v_51: int, v_52: int :: { _module.__default.StringMiddle#requires(v_50, v_51, v_52) } (_module.__default.StringMiddle#requires(v_50, v_51, v_52) == true));
axiom (forall v_50: Seq, v_51: int, v_52: int :: { _module.__default.StringMiddle#requires(v_50, v_51, v_52) } (_module.__default.StringMiddle#requires(v_50, v_51, v_52) ==> _module.__default.StringMiddle#canCall(v_50, v_51, v_52)));
axiom (forall v_50: Seq, v_51: int, v_52: int :: { _module.__default.StringMiddle(v_50, v_51, v_52) } _module.__default.StringMiddle#canCall(v_50, v_51, v_52));
function $StrLit#Id(s: Seq): int;
const $StrLit#0: Seq;
axiom (Seq#Length($StrLit#0) == 6);
axiom ($StrLit#Id($StrLit#0) == 0);
axiom (forall $i: int :: { Seq#Index($StrLit#0, $i) } (((0 <= $i) && ($i < 6)) ==> (Seq#Index($StrLit#0, $i) == (if ($i < 3) then (if ($i < 1) then Box_Char(char#FromInt(109)) else (if ($i < 2) then Box_Char(char#FromInt(105)) else Box_Char(char#FromInt(100)))) else (if ($i < 4) then Box_Char(char#FromInt(100)) else (if ($i < 5) then Box_Char(char#FromInt(108)) else Box_Char(char#FromInt(101))))))));
axiom (forall $x: Box :: { Seq#Contains($StrLit#0, $x) } (Seq#Contains($StrLit#0, $x) <==> ((((($x == Box_Char(char#FromInt(109))) || ($x == Box_Char(char#FromInt(105)))) || ($x == Box_Char(char#FromInt(100)))) || ($x == Box_Char(char#FromInt(108)))) || ($x == Box_Char(char#FromInt(101))))));
const $StrLit#1: Seq;
axiom (Seq#Length($StrLit#1) == 5);
axiom ($StrLit#Id($StrLit#1) == 1);
axiom (forall $i: int :: { Seq#Index($StrLit#1, $i) } (((0 <= $i) && ($i < 5)) ==> (Seq#Index($StrLit#1, $i) == (if ($i < 2) then (if ($i < 1) then Box_Char(char#FromInt(111)) else Box_Char(char#FromInt(116))) else (if ($i < 3) then Box_Char(char#FromInt(104)) else (if ($i < 4) then Box_Char(char#FromInt(101)) else Box_Char(char#FromInt(114))))))));
axiom (forall $x: Box :: { Seq#Contains($StrLit#1, $x) } (Seq#Contains($StrLit#1, $x) <==> ((((($x == Box_Char(char#FromInt(111))) || ($x == Box_Char(char#FromInt(116)))) || ($x == Box_Char(char#FromInt(104)))) || ($x == Box_Char(char#FromInt(101)))) || ($x == Box_Char(char#FromInt(114))))));
axiom (forall v_50: Seq, v_51: int, v_52: int :: { _module.__default.StringMiddle(v_50, v_51, v_52) } (_module.__default.StringMiddle#canCall(v_50, v_51, v_52) ==> ((((_module.__default.P#canCall(v_51) && ((_module.__default.P(v_51) && !(Seq#Equal(v_50, LitSeq($StrLit#0)))) ==> _module.__default.P#canCall(v_52))) && ((((_module.__default.P(v_51) && !(Seq#Equal(v_50, LitSeq($StrLit#0)))) && _module.__default.P(v_52)) && !(Seq#Equal(v_50, LitSeq($StrLit#1)))) ==> _module.__default.F#canCall(v_51))) && ((((_module.__default.P(v_51) && !(Seq#Equal(v_50, LitSeq($StrLit#0)))) && _module.__default.P(v_52)) && !(Seq#Equal(v_50, LitSeq($StrLit#1)))) ==> _module.__default.P#canCall(_module.__default.F(v_51)))) && (_module.__default.StringMiddle(v_50, v_51, v_52) == ((((_module.__default.P(v_51) && !(Seq#Equal(v_50, LitSeq($StrLit#0)))) && _module.__default.P(v_52)) && !(Seq#Equal(v_50, LitSeq($StrLit#1)))) && _module.__default.P(_module.__default.F(v_51)))))));
function _module.__default.FunctionValue(v_53: HandleType, v_54: int, v_55: int): bool;
function _module.__default.FunctionValue#canCall(v_53: HandleType, v_54: int, v_55: int): bool;
function _module.__default.FunctionValue#requires(v_53: HandleType, v_54: int, v_55: int): bool;
axiom (forall v_53: HandleType, v_54: int, v_55: int :: { _module.__default.FunctionValue#requires(v_53, v_54, v_55) } (_module.__default.FunctionValue#requires(v_53, v_54, v_55) == true));
axiom (forall v_53: HandleType, v_54: int, v_55: int :: { _module.__default.FunctionValue#requires(v_53, v_54, v_55) } (_module.__default.FunctionValue#requires(v_53, v_54, v_55) ==> _module.__default.FunctionValue#canCall(v_53, v_54, v_55)));
axiom (forall v_53: HandleType, v_54: int, v_55: int :: { _module.__default.FunctionValue(v_53, v_54, v_55) } _module.__default.FunctionValue#canCall(v_53, v_54, v_55));
const FnHandle_52: HandleType;
axiom (forall la_0: Box :: { Apply#1(FnHandle_52, la_0) } (Apply#1(FnHandle_52, la_0) == Box_Bool(_module.__default.P(Unbox_Int(la_0)))));
axiom (forall lu_0: int :: { _module.__default.P(lu_0) } (Apply#1(FnHandle_52, Box_Int(lu_0)) == Box_Bool(_module.__default.P(lu_0))));
axiom (forall la_0: Box :: { Requires#1(FnHandle_52, la_0) } (Requires#1(FnHandle_52, la_0) == _module.__default.P#requires(Unbox_Int(la_0))));
axiom (forall la_0: Box :: { Reads#1(FnHandle_52, la_0) } (Reads#1(FnHandle_52, la_0) == Set#Empty()));
axiom (forall v_53: HandleType, v_54: int, v_55: int :: { _module.__default.FunctionValue(v_53, v_54, v_55) } (_module.__default.FunctionValue#canCall(v_53, v_54, v_55) ==> ((((_module.__default.P#canCall(v_54) && (((_module.__default.P(v_54) && (v_53 == FnHandle_52)) && Unbox_Bool(Apply#1(v_53, Box_Int(v_54)))) ==> _module.__default.P#canCall(v_55))) && ((((_module.__default.P(v_54) && (v_53 == FnHandle_52)) && Unbox_Bool(Apply#1(v_53, Box_Int(v_54)))) && _module.__default.P(v_55)) ==> _module.__default.F#canCall(v_54))) && ((((_module.__default.P(v_54) && (v_53 == FnHandle_52)) && Unbox_Bool(Apply#1(v_53, Box_Int(v_54)))) && _module.__default.P(v_55)) ==> _module.__default.P#canCall(_module.__default.F(v_54)))) && (_module.__default.FunctionValue(v_53, v_54, v_55) == ((((_module.__default.P(v_54) && (v_53 == FnHandle_52)) && Unbox_Bool(Apply#1(v_53, Box_Int(v_54)))) && _module.__default.P(v_55)) && _module.__default.P(_module.__default.F(v_54)))))));
function _module.__default.LetFirst(v_56: int, v_57: int): bool;
function _module.__default.LetFirst#canCall(v_56: int, v_57: int): bool;
function _module.__default.LetFirst#requires(v_56: int, v_57: int): bool;
axiom (forall v_56: int, v_57: int :: { _module.__default.LetFirst#requires(v_56, v_57) } (_module.__default.LetFirst#requires(v_56, v_57) == true));
axiom (forall v_56: int, v_57: int :: { _module.__default.LetFirst#requires(v_56, v_57) } (_module.__default.LetFirst#requires(v_56, v_57) ==> _module.__default.LetFirst#canCall(v_56, v_57)));
axiom (forall v_56: int, v_57: int :: { _module.__default.LetFirst(v_56, v_57) } _module.__default.LetFirst#canCall(v_56, v_57));
axiom (forall v_56: int, v_57: int :: { _module.__default.LetFirst(v_56, v_57) } (_module.__default.LetFirst#canCall(v_56, v_57) ==> ((((((_module.__default.F#canCall(v_56) && (var let_102 := _module.__default.F(v_56); _module.__default.P#canCall(let_102))) && ((var let_102 := _module.__default.F(v_56); (_module.__default.P(let_102) && (v_57 < let_102))) ==> _module.__default.P#canCall(v_56))) && (((var let_102 := _module.__default.F(v_56); (_module.__default.P(let_102) && (v_57 < let_102))) && _module.__default.P(v_56)) ==> _module.__default.P#canCall(v_57))) && ((((var let_102 := _module.__default.F(v_56); (_module.__default.P(let_102) && (v_57 < let_102))) && _module.__default.P(v_56)) && _module.__default.P(v_57)) ==> _module.__default.F#canCall(v_57))) && ((((var let_102 := _module.__default.F(v_56); (_module.__default.P(let_102) && (v_57 < let_102))) && _module.__default.P(v_56)) && _module.__default.P(v_57)) ==> _module.__default.P#canCall(_module.__default.F(v_57)))) && (_module.__default.LetFirst(v_56, v_57) == ((((var let_102 := _module.__default.F(v_56); (_module.__default.P(let_102) && (v_57 < let_102))) && _module.__default.P(v_56)) && _module.__default.P(v_57)) && _module.__default.P(_module.__default.F(v_57)))))));
function _module.__default.LetMiddle(v_58: int, v_59: int): bool;
function _module.__default.LetMiddle#canCall(v_58: int, v_59: int): bool;
function _module.__default.LetMiddle#requires(v_58: int, v_59: int): bool;
axiom (forall v_58: int, v_59: int :: { _module.__default.LetMiddle#requires(v_58, v_59) } (_module.__default.LetMiddle#requires(v_58, v_59) == true));
axiom (forall v_58: int, v_59: int :: { _module.__default.LetMiddle#requires(v_58, v_59) } (_module.__default.LetMiddle#requires(v_58, v_59) ==> _module.__default.LetMiddle#canCall(v_58, v_59)));
axiom (forall v_58: int, v_59: int :: { _module.__default.LetMiddle(v_58, v_59) } _module.__default.LetMiddle#canCall(v_58, v_59));
axiom (forall v_58: int, v_59: int :: { _module.__default.LetMiddle(v_58, v_59) } (_module.__default.LetMiddle#canCall(v_58, v_59) ==> ((((((_module.__default.P#canCall(v_58) && (_module.__default.P(v_58) ==> _module.__default.F#canCall(v_58))) && (var let_103 := _module.__default.F(v_58), let_104 := v_59; (((_module.__default.P(v_58) && (let_104 < let_103)) ==> _module.__default.P#canCall(let_103)) && ((_module.__default.P(v_58) && ((let_104 < let_103) && _module.__default.P(let_103))) ==> _module.__default.P#canCall(let_104))))) && ((_module.__default.P(v_58) && (var let_103 := _module.__default.F(v_58), let_104 := v_59; (((let_104 < let_103) && _module.__default.P(let_103)) && _module.__default.P(let_104)))) ==> _module.__default.P#canCall(v_59))) && (((_module.__default.P(v_58) && (var let_103 := _module.__default.F(v_58), let_104 := v_59; (((let_104 < let_103) && _module.__default.P(let_103)) && _module.__default.P(let_104)))) && _module.__default.P(v_59)) ==> _module.__default.F#canCall(v_59))) && (((_module.__default.P(v_58) && (var let_103 := _module.__default.F(v_58), let_104 := v_59; (((let_104 < let_103) && _module.__default.P(let_103)) && _module.__default.P(let_104)))) && _module.__default.P(v_59)) ==> _module.__default.P#canCall(_module.__default.F(v_59)))) && (_module.__default.LetMiddle(v_58, v_59) == (((_module.__default.P(v_58) && (var let_103 := _module.__default.F(v_58), let_104 := v_59; (((let_104 < let_103) && _module.__default.P(let_103)) && _module.__default.P(let_104)))) && _module.__default.P(v_59)) && _module.__default.P(_module.__default.F(v_59)))))));
function _module.__default.LetLast(v_60: int, v_61: int): bool;
function _module.__default.LetLast#canCall(v_60: int, v_61: int): bool;
function _module.__default.LetLast#requires(v_60: int, v_61: int): bool;
axiom (forall v_60: int, v_61: int :: { _module.__default.LetLast#requires(v_60, v_61) } (_module.__default.LetLast#requires(v_60, v_61) == true));
axiom (forall v_60: int, v_61: int :: { _module.__default.LetLast#requires(v_60, v_61) } (_module.__default.LetLast#requires(v_60, v_61) ==> _module.__default.LetLast#canCall(v_60, v_61)));
axiom (forall v_60: int, v_61: int :: { _module.__default.LetLast(v_60, v_61) } _module.__default.LetLast#canCall(v_60, v_61));
axiom (forall v_60: int, v_61: int :: { _module.__default.LetLast(v_60, v_61) } (_module.__default.LetLast#canCall(v_60, v_61) ==> ((((_module.__default.P#canCall(v_60) && (_module.__default.P(v_60) ==> _module.__default.P#canCall(v_61))) && ((_module.__default.P(v_60) && _module.__default.P(v_61)) ==> _module.__default.F#canCall(v_60))) && (var let_105 := _module.__default.F(v_60); ((((_module.__default.P(v_60) && _module.__default.P(v_61)) && (LitInt(0) < let_105)) ==> _module.__default.P#canCall(v_61)) && (((_module.__default.P(v_60) && _module.__default.P(v_61)) && ((LitInt(0) < let_105) && _module.__default.P(v_61))) ==> _module.__default.P#canCall(let_105))))) && (_module.__default.LetLast(v_60, v_61) == ((_module.__default.P(v_60) && _module.__default.P(v_61)) && (var let_105 := _module.__default.F(v_60); (((LitInt(0) < let_105) && _module.__default.P(v_61)) && _module.__default.P(let_105))))))));
function _module.__default.LetComp(v_62: int, v_63: int): bool;
function _module.__default.LetComp#canCall(v_62: int, v_63: int): bool;
function _module.__default.LetComp#requires(v_62: int, v_63: int): bool;
axiom (forall v_62: int, v_63: int :: { _module.__default.LetComp#requires(v_62, v_63) } (_module.__default.LetComp#requires(v_62, v_63) == true));
axiom (forall v_62: int, v_63: int :: { _module.__default.LetComp#requires(v_62, v_63) } (_module.__default.LetComp#requires(v_62, v_63) ==> _module.__default.LetComp#canCall(v_62, v_63)));
axiom (forall v_62: int, v_63: int :: { _module.__default.LetComp(v_62, v_63) } _module.__default.LetComp#canCall(v_62, v_63));
function Comp_53(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_53(cc_0)[cx] } (Comp_53(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
function Comp_54(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_54(cc_0)[cx] } (Comp_54(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
function Comp_55(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_55(cc_0)[cx] } (Comp_55(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
function Comp_56(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_56(cc_0)[cx] } (Comp_56(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
axiom (forall v_62: int, v_63: int :: { _module.__default.LetComp(v_62, v_63) } (_module.__default.LetComp#canCall(v_62, v_63) ==> (((((_module.__default.P#canCall(v_62) && (var let_107 := Set#Card(Comp_53(v_62)); (((_module.__default.P(v_62) && (LitInt(0) < let_107)) ==> _module.__default.P#canCall(let_107)) && ((_module.__default.P(v_62) && ((LitInt(0) < let_107) && _module.__default.P(let_107))) ==> _module.__default.P#canCall(v_63))))) && ((_module.__default.P(v_62) && (var let_107 := Set#Card(Comp_54(v_62)); (((LitInt(0) < let_107) && _module.__default.P(let_107)) && _module.__default.P(v_63)))) ==> _module.__default.P#canCall(v_63))) && (((_module.__default.P(v_62) && (var let_107 := Set#Card(Comp_55(v_62)); (((LitInt(0) < let_107) && _module.__default.P(let_107)) && _module.__default.P(v_63)))) && _module.__default.P(v_63)) ==> _module.__default.F#canCall(v_63))) && (((_module.__default.P(v_62) && (var let_107 := Set#Card(Comp_55(v_62)); (((LitInt(0) < let_107) && _module.__default.P(let_107)) && _module.__default.P(v_63)))) && _module.__default.P(v_63)) ==> _module.__default.P#canCall(_module.__default.F(v_63)))) && (_module.__default.LetComp(v_62, v_63) == (((_module.__default.P(v_62) && (var let_107 := Set#Card(Comp_56(v_62)); (((LitInt(0) < let_107) && _module.__default.P(let_107)) && _module.__default.P(v_63)))) && _module.__default.P(v_63)) && _module.__default.P(_module.__default.F(v_63)))))));
function Comp_57(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_57(cc_0)[cx] } (Comp_57(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
function Comp_58(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_58(cc_0)[cx] } (Comp_58(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
function Comp_59(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_59(cc_0)[cx] } (Comp_59(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
function Comp_60(cc_0: int): [Box]bool;
axiom (forall cc_0: int, cx: Box :: { Comp_60(cc_0)[cx] } (Comp_60(cc_0)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < LitInt(10))) && (cc_0 < Unbox_Int(cx)))));
function _module.__default.SuchThatFirst(v_64: int, v_65: int): bool;
function _module.__default.SuchThatFirst#canCall(v_64: int, v_65: int): bool;
function _module.__default.SuchThatFirst#requires(v_64: int, v_65: int): bool;
axiom (forall v_64: int, v_65: int :: { _module.__default.SuchThatFirst#requires(v_64, v_65) } (_module.__default.SuchThatFirst#requires(v_64, v_65) == true));
axiom (forall v_64: int, v_65: int :: { _module.__default.SuchThatFirst#requires(v_64, v_65) } (_module.__default.SuchThatFirst#requires(v_64, v_65) ==> _module.__default.SuchThatFirst#canCall(v_64, v_65)));
axiom (forall v_64: int, v_65: int :: { _module.__default.SuchThatFirst(v_64, v_65) } _module.__default.SuchThatFirst#canCall(v_64, v_65));
function LetST_61(lc_0: int): int;
axiom (forall lc_0: int :: { LetST_61(lc_0) } (((lc_0 < (lc_0 + 1)) || ((lc_0 < 0) || (exists $st_108: int :: (lc_0 < $st_108)))) ==> (lc_0 < LetST_61(lc_0))));
function LetST_62(lc_0: int): int;
axiom (forall lc_0: int :: { LetST_62(lc_0) } (((lc_0 < (lc_0 + 1)) || ((lc_0 < 0) || (exists $st_108: int :: (lc_0 < $st_108)))) ==> (lc_0 < LetST_62(lc_0))));
function LetST_63(lc_0: int): int;
axiom (forall lc_0: int :: { LetST_63(lc_0) } (((lc_0 < (lc_0 + 1)) || ((lc_0 < 0) || (exists $st_108: int :: (lc_0 < $st_108)))) ==> (lc_0 < LetST_63(lc_0))));
function LetST_64(lc_0: int): int;
axiom (forall lc_0: int :: { LetST_64(lc_0) } (((lc_0 < (lc_0 + 1)) || ((lc_0 < 0) || (exists $st_108: int :: (lc_0 < $st_108)))) ==> (lc_0 < LetST_64(lc_0))));
axiom (forall v_64: int, v_65: int :: { _module.__default.SuchThatFirst(v_64, v_65) } (_module.__default.SuchThatFirst#canCall(v_64, v_65) ==> (((((_module.__default.P(LetST_61(v_64)) ==> _module.__default.P#canCall(v_64)) && ((_module.__default.P(LetST_62(v_64)) && _module.__default.P(v_64)) ==> _module.__default.P#canCall(v_65))) && (((_module.__default.P(LetST_63(v_64)) && _module.__default.P(v_64)) && _module.__default.P(v_65)) ==> _module.__default.F#canCall(v_64))) && (((_module.__default.P(LetST_63(v_64)) && _module.__default.P(v_64)) && _module.__default.P(v_65)) ==> _module.__default.P#canCall(_module.__default.F(v_64)))) && (_module.__default.SuchThatFirst(v_64, v_65) == (((_module.__default.P(LetST_64(v_64)) && _module.__default.P(v_64)) && _module.__default.P(v_65)) && _module.__default.P(_module.__default.F(v_64)))))));
function LetST_65(lc_0: int): int;
axiom (forall lc_0: int :: { LetST_65(lc_0) } (((lc_0 < (lc_0 + 1)) || ((lc_0 < 0) || (exists $st_108: int :: (lc_0 < $st_108)))) ==> (lc_0 < LetST_65(lc_0))));
function LetST_66(lc_0: int): int;
axiom (forall lc_0: int :: { LetST_66(lc_0) } (((lc_0 < (lc_0 + 1)) || ((lc_0 < 0) || (exists $st_108: int :: (lc_0 < $st_108)))) ==> (lc_0 < LetST_66(lc_0))));
function LetST_67(lc_0: int): int;
axiom (forall lc_0: int :: { LetST_67(lc_0) } (((lc_0 < (lc_0 + 1)) || ((lc_0 < 0) || (exists $st_108: int :: (lc_0 < $st_108)))) ==> (lc_0 < LetST_67(lc_0))));
function LetST_68(lc_0: int): int;
axiom (forall lc_0: int :: { LetST_68(lc_0) } (((lc_0 < (lc_0 + 1)) || ((lc_0 < 0) || (exists $st_108: int :: (lc_0 < $st_108)))) ==> (lc_0 < LetST_68(lc_0))));
function _module.__default.SuchThatMiddle(v_66: int, v_67: int): bool;
function _module.__default.SuchThatMiddle#canCall(v_66: int, v_67: int): bool;
function _module.__default.SuchThatMiddle#requires(v_66: int, v_67: int): bool;
axiom (forall v_66: int, v_67: int :: { _module.__default.SuchThatMiddle#requires(v_66, v_67) } (_module.__default.SuchThatMiddle#requires(v_66, v_67) == true));
axiom (forall v_66: int, v_67: int :: { _module.__default.SuchThatMiddle#requires(v_66, v_67) } (_module.__default.SuchThatMiddle#requires(v_66, v_67) ==> _module.__default.SuchThatMiddle#canCall(v_66, v_67)));
axiom (forall v_66: int, v_67: int :: { _module.__default.SuchThatMiddle(v_66, v_67) } _module.__default.SuchThatMiddle#canCall(v_66, v_67));
function LetST_69(lc_0: int): int;
axiom (forall lc_0: int :: { LetST_69(lc_0) } (((lc_0 < (lc_0 + 1)) || ((lc_0 < 0) || (exists $st_109: int :: (lc_0 < $st_109)))) ==> (lc_0 < LetST_69(lc_0))));
function LetST_70(lc_0: int): int;
axiom (forall lc_0: int :: { LetST_70(lc_0) } (((lc_0 < (lc_0 + 1)) || ((lc_0 < 0) || (exists $st_109: int :: (lc_0 < $st_109)))) ==> (lc_0 < LetST_70(lc_0))));
function LetST_71(lc_0: int): int;
axiom (forall lc_0: int :: { LetST_71(lc_0) } (((lc_0 < (lc_0 + 1)) || ((lc_0 < 0) || (exists $st_109: int :: (lc_0 < $st_109)))) ==> (lc_0 < LetST_71(lc_0))));
function LetST_72(lc_0: int): int;
axiom (forall lc_0: int :: { LetST_72(lc_0) } (((lc_0 < (lc_0 + 1)) || ((lc_0 < 0) || (exists $st_109: int :: (lc_0 < $st_109)))) ==> (lc_0 < LetST_72(lc_0))));
axiom (forall v_66: int, v_67: int :: { _module.__default.SuchThatMiddle(v_66, v_67) } (_module.__default.SuchThatMiddle#canCall(v_66, v_67) ==> ((((((_module.__default.P#canCall(v_66) && (!((_module.__default.P(v_66) || _module.__default.P(LetST_69(v_66)))) ==> _module.__default.P#canCall(v_67))) && (!(((_module.__default.P(v_66) || _module.__default.P(LetST_70(v_66))) || _module.__default.P(v_67))) ==> _module.__default.F#canCall(v_66))) && (!(((_module.__default.P(v_66) || _module.__default.P(LetST_70(v_66))) || _module.__default.P(v_67))) ==> _module.__default.P#canCall(_module.__default.F(v_66)))) && (!((((_module.__default.P(v_66) || _module.__default.P(LetST_71(v_66))) || _module.__default.P(v_67)) || _module.__default.P(_module.__default.F(v_66)))) ==> _module.__default.F#canCall(v_67))) && (!((((_module.__default.P(v_66) || _module.__default.P(LetST_71(v_66))) || _module.__default.P(v_67)) || _module.__default.P(_module.__default.F(v_66)))) ==> _module.__default.P#canCall(_module.__default.F(v_67)))) && (_module.__default.SuchThatMiddle(v_66, v_67) == ((((_module.__default.P(v_66) || _module.__default.P(LetST_72(v_66))) || _module.__default.P(v_67)) || _module.__default.P(_module.__default.F(v_66))) || _module.__default.P(_module.__default.F(v_67)))))));
function LetST_73(lc_0: int): int;
axiom (forall lc_0: int :: { LetST_73(lc_0) } (((lc_0 < (lc_0 + 1)) || ((lc_0 < 0) || (exists $st_109: int :: (lc_0 < $st_109)))) ==> (lc_0 < LetST_73(lc_0))));
function LetST_74(lc_0: int): int;
axiom (forall lc_0: int :: { LetST_74(lc_0) } (((lc_0 < (lc_0 + 1)) || ((lc_0 < 0) || (exists $st_109: int :: (lc_0 < $st_109)))) ==> (lc_0 < LetST_74(lc_0))));
function LetST_75(lc_0: int): int;
axiom (forall lc_0: int :: { LetST_75(lc_0) } (((lc_0 < (lc_0 + 1)) || ((lc_0 < 0) || (exists $st_109: int :: (lc_0 < $st_109)))) ==> (lc_0 < LetST_75(lc_0))));
function LetST_76(lc_0: int): int;
axiom (forall lc_0: int :: { LetST_76(lc_0) } (((lc_0 < (lc_0 + 1)) || ((lc_0 < 0) || (exists $st_109: int :: (lc_0 < $st_109)))) ==> (lc_0 < LetST_76(lc_0))));
function _module.__default.BoundFirst(v_68: Seq, v_69: int, v_70: int): bool;
function _module.__default.BoundFirst#canCall(v_68: Seq, v_69: int, v_70: int): bool;
function _module.__default.BoundFirst#requires(v_68: Seq, v_69: int, v_70: int): bool;
axiom (forall v_68: Seq, v_69: int, v_70: int :: { _module.__default.BoundFirst#requires(v_68, v_69, v_70) } (_module.__default.BoundFirst#requires(v_68, v_69, v_70) == true));
axiom (forall v_68: Seq, v_69: int, v_70: int :: { _module.__default.BoundFirst#requires(v_68, v_69, v_70) } (_module.__default.BoundFirst#requires(v_68, v_69, v_70) ==> _module.__default.BoundFirst#canCall(v_68, v_69, v_70)));
axiom (forall v_68: Seq, v_69: int, v_70: int :: { _module.__default.BoundFirst(v_68, v_69, v_70) } _module.__default.BoundFirst#canCall(v_68, v_69, v_70));
axiom (forall v_68: Seq, v_69: int, v_70: int :: { _module.__default.BoundFirst(v_68, v_69, v_70) } (_module.__default.BoundFirst#canCall(v_68, v_69, v_70) ==> (_module.__default.BoundFirst(v_68, v_69, v_70) == (forall q_110: int :: { Seq#Index(v_68, q_110) } ((((((LitInt(0) <= q_110) && (q_110 < Seq#Length(v_68))) && _module.__default.P(v_69)) && _module.__default.P(v_70)) && _module.__default.P(_module.__default.F(v_69))) ==> _module.__default.P(Unbox_Int(Seq#Index(v_68, q_110))))))));
function _module.__default.BoundMiddle(v_71: Seq, v_72: int, v_73: int): bool;
function _module.__default.BoundMiddle#canCall(v_71: Seq, v_72: int, v_73: int): bool;
function _module.__default.BoundMiddle#requires(v_71: Seq, v_72: int, v_73: int): bool;
axiom (forall v_71: Seq, v_72: int, v_73: int :: { _module.__default.BoundMiddle#requires(v_71, v_72, v_73) } (_module.__default.BoundMiddle#requires(v_71, v_72, v_73) == true));
axiom (forall v_71: Seq, v_72: int, v_73: int :: { _module.__default.BoundMiddle#requires(v_71, v_72, v_73) } (_module.__default.BoundMiddle#requires(v_71, v_72, v_73) ==> _module.__default.BoundMiddle#canCall(v_71, v_72, v_73)));
axiom (forall v_71: Seq, v_72: int, v_73: int :: { _module.__default.BoundMiddle(v_71, v_72, v_73) } _module.__default.BoundMiddle#canCall(v_71, v_72, v_73));
axiom (forall v_71: Seq, v_72: int, v_73: int :: { _module.__default.BoundMiddle(v_71, v_72, v_73) } (_module.__default.BoundMiddle#canCall(v_71, v_72, v_73) ==> ((_module.__default.P#canCall(v_72) && (_module.__default.P(v_72) ==> _module.__default.P#canCall(v_73))) && (_module.__default.BoundMiddle(v_71, v_72, v_73) == (exists q_111: int :: { Seq#Index(v_71, q_111) } ((((((_module.__default.P(v_72) && _module.__default.P(v_73)) && (v_73 < v_72)) && ((LitInt(0) <= q_111) && (q_111 < Seq#Length(v_71)))) && _module.__default.P(Unbox_Int(Seq#Index(v_71, q_111)))) && _module.__default.P(_module.__default.F(v_72))) && _module.__default.P(_module.__default.F(v_73))))))));
function _module.__default.BoundLast(v_74: Seq, v_75: int, v_76: int): bool;
function _module.__default.BoundLast#canCall(v_74: Seq, v_75: int, v_76: int): bool;
function _module.__default.BoundLast#requires(v_74: Seq, v_75: int, v_76: int): bool;
axiom (forall v_74: Seq, v_75: int, v_76: int :: { _module.__default.BoundLast#requires(v_74, v_75, v_76) } (_module.__default.BoundLast#requires(v_74, v_75, v_76) == true));
axiom (forall v_74: Seq, v_75: int, v_76: int :: { _module.__default.BoundLast#requires(v_74, v_75, v_76) } (_module.__default.BoundLast#requires(v_74, v_75, v_76) ==> _module.__default.BoundLast#canCall(v_74, v_75, v_76)));
axiom (forall v_74: Seq, v_75: int, v_76: int :: { _module.__default.BoundLast(v_74, v_75, v_76) } _module.__default.BoundLast#canCall(v_74, v_75, v_76));
axiom (forall v_74: Seq, v_75: int, v_76: int :: { _module.__default.BoundLast(v_74, v_75, v_76) } (_module.__default.BoundLast#canCall(v_74, v_75, v_76) ==> ((((_module.__default.P#canCall(v_75) && ((_module.__default.P(v_75) && (forall q_112: int :: { _module.__default.P(q_112) } (((LitInt(0) <= q_112) && (q_112 < Seq#Length(v_74))) ==> ((((_module.__default.P(v_75) || (v_76 < v_75)) || _module.__default.P(v_76)) || _module.__default.P(_module.__default.F(v_75))) || _module.__default.P(q_112))))) ==> _module.__default.P#canCall(v_76))) && (((_module.__default.P(v_75) && (forall q_112: int :: { _module.__default.P(q_112) } (((LitInt(0) <= q_112) && (q_112 < Seq#Length(v_74))) ==> ((((_module.__default.P(v_75) || (v_76 < v_75)) || _module.__default.P(v_76)) || _module.__default.P(_module.__default.F(v_75))) || _module.__default.P(q_112))))) && _module.__default.P(v_76)) ==> _module.__default.F#canCall(v_76))) && (((_module.__default.P(v_75) && (forall q_112: int :: { _module.__default.P(q_112) } (((LitInt(0) <= q_112) && (q_112 < Seq#Length(v_74))) ==> ((((_module.__default.P(v_75) || (v_76 < v_75)) || _module.__default.P(v_76)) || _module.__default.P(_module.__default.F(v_75))) || _module.__default.P(q_112))))) && _module.__default.P(v_76)) ==> _module.__default.P#canCall(_module.__default.F(v_76)))) && (_module.__default.BoundLast(v_74, v_75, v_76) == (((_module.__default.P(v_75) && (forall q_112: int :: { _module.__default.P(q_112) } (((LitInt(0) <= q_112) && (q_112 < Seq#Length(v_74))) ==> ((((_module.__default.P(v_75) || (v_76 < v_75)) || _module.__default.P(v_76)) || _module.__default.P(_module.__default.F(v_75))) || _module.__default.P(q_112))))) && _module.__default.P(v_76)) && _module.__default.P(_module.__default.F(v_76)))))));
function _module.__default.BoundLet(v_77: Seq, v_78: int, v_79: int): bool;
function _module.__default.BoundLet#canCall(v_77: Seq, v_78: int, v_79: int): bool;
function _module.__default.BoundLet#requires(v_77: Seq, v_78: int, v_79: int): bool;
axiom (forall v_77: Seq, v_78: int, v_79: int :: { _module.__default.BoundLet#requires(v_77, v_78, v_79) } (_module.__default.BoundLet#requires(v_77, v_78, v_79) == true));
axiom (forall v_77: Seq, v_78: int, v_79: int :: { _module.__default.BoundLet#requires(v_77, v_78, v_79) } (_module.__default.BoundLet#requires(v_77, v_78, v_79) ==> _module.__default.BoundLet#canCall(v_77, v_78, v_79)));
axiom (forall v_77: Seq, v_78: int, v_79: int :: { _module.__default.BoundLet(v_77, v_78, v_79) } _module.__default.BoundLet#canCall(v_77, v_78, v_79));
axiom (forall v_77: Seq, v_78: int, v_79: int :: { _module.__default.BoundLet(v_77, v_78, v_79) } (_module.__default.BoundLet#canCall(v_77, v_78, v_79) ==> (_module.__default.BoundLet(v_77, v_78, v_79) == (forall q_113: int :: { Seq#Index(v_77, q_113) } (((LitInt(0) <= q_113) && (q_113 < Seq#Length(v_77))) ==> (var let_114 := Unbox_Int(Seq#Index(v_77, q_113)), let_115 := _module.__default.F(v_78); (((((v_79 < v_78) && _module.__default.P(let_115)) && _module.__default.P(v_79)) && _module.__default.P(let_114)) && _module.__default.P(v_78))))))));
function _module.__default.Conditional(v_80: int, v_81: int): bool;
function _module.__default.Conditional#canCall(v_80: int, v_81: int): bool;
function _module.__default.Conditional#requires(v_80: int, v_81: int): bool;
axiom (forall v_80: int, v_81: int :: { _module.__default.Conditional#requires(v_80, v_81) } (_module.__default.Conditional#requires(v_80, v_81) == true));
axiom (forall v_80: int, v_81: int :: { _module.__default.Conditional#requires(v_80, v_81) } (_module.__default.Conditional#requires(v_80, v_81) ==> _module.__default.Conditional#canCall(v_80, v_81)));
axiom (forall v_80: int, v_81: int :: { _module.__default.Conditional(v_80, v_81) } _module.__default.Conditional#canCall(v_80, v_81));
axiom (forall v_80: int, v_81: int :: { _module.__default.Conditional(v_80, v_81) } (_module.__default.Conditional#canCall(v_80, v_81) ==> (((((((((_module.__default.P#canCall(v_80) && (_module.__default.P(v_80) ==> _module.__default.P#canCall(v_81))) && (((_module.__default.P(v_80) && _module.__default.P(v_81)) && (v_81 < v_80)) ==> _module.__default.F#canCall(v_80))) && (((_module.__default.P(v_80) && _module.__default.P(v_81)) && (v_81 < v_80)) ==> _module.__default.P#canCall(_module.__default.F(v_80)))) && ((((_module.__default.P(v_80) && _module.__default.P(v_81)) && (v_81 < v_80)) && (_module.__default.P(_module.__default.F(v_80)) && (LitInt(0) < v_80))) ==> _module.__default.F#canCall(v_81))) && ((((_module.__default.P(v_80) && _module.__default.P(v_81)) && (v_81 < v_80)) && (_module.__default.P(_module.__default.F(v_80)) && (LitInt(0) < v_80))) ==> _module.__default.P#canCall(_module.__default.F(v_81)))) && ((((_module.__default.P(v_80) && _module.__default.P(v_81)) && (v_81 < v_80)) && ((_module.__default.P(_module.__default.F(v_80)) && (LitInt(0) < v_80)) && _module.__default.P(_module.__default.F(v_81)))) ==> _module.__default.P#canCall((v_80 + v_81)))) && (!(((_module.__default.P(v_80) && _module.__default.P(v_81)) && (v_81 < v_80))) ==> _module.__default.P#canCall(v_80))) && ((!(((_module.__default.P(v_80) && _module.__default.P(v_81)) && (v_81 < v_80))) && !((_module.__default.P(v_80) || (LitInt(0) < v_81)))) ==> _module.__default.P#canCall((v_80 - v_81)))) && (_module.__default.Conditional(v_80, v_81) == (if ((_module.__default.P(v_80) && _module.__default.P(v_81)) && (v_81 < v_80)) then (((_module.__default.P(_module.__default.F(v_80)) && (LitInt(0) < v_80)) && _module.__default.P(_module.__default.F(v_81))) && _module.__default.P((v_80 + v_81))) else ((_module.__default.P(v_80) || (LitInt(0) < v_81)) || _module.__default.P((v_80 - v_81))))))));
function _module.__default.Heap($Heap: Heap, v_82: ref, v_83: ref, v_84: int): bool;
function _module.__default.Heap#canCall($Heap: Heap, v_82: ref, v_83: ref, v_84: int): bool;
function _module.__default.Heap#requires($Heap: Heap, v_82: ref, v_83: ref, v_84: int): bool;
axiom (forall $Heap: Heap, v_82: ref, v_83: ref, v_84: int :: { _module.__default.Heap#requires($Heap, v_82, v_83, v_84) } (_module.__default.Heap#requires($Heap, v_82, v_83, v_84) == (v_82 != null)));
axiom (forall $Heap: Heap, v_82: ref, v_83: ref, v_84: int :: { _module.__default.Heap#requires($Heap, v_82, v_83, v_84) } (_module.__default.Heap#requires($Heap, v_82, v_83, v_84) ==> _module.__default.Heap#canCall($Heap, v_82, v_83, v_84)));
axiom (forall $Heap: Heap, v_82: ref, v_83: ref, v_84: int :: { _module.__default.Heap($Heap, v_82, v_83, v_84) } ((v_82 != null) ==> _module.__default.Heap#canCall($Heap, v_82, v_83, v_84)));
axiom (forall $Heap: Heap, v_82: ref, v_83: ref, v_84: int :: { _module.__default.Heap($Heap, v_82, v_83, v_84) } (_module.__default.Heap#canCall($Heap, v_82, v_83, v_84) ==> (((((!((v_83 == null)) ==> _module.__default.ReadsCell#canCall($Heap, v_83)) && (((!((v_83 == null)) && _module.__default.ReadsCell($Heap, v_83)) && (v_84 < Unbox_Int(read($Heap, v_82, _module.Cell.data)))) ==> _module.__default.ReadsCell#canCall($Heap, v_82))) && ((((!((v_83 == null)) && _module.__default.ReadsCell($Heap, v_83)) && (v_84 < Unbox_Int(read($Heap, v_82, _module.Cell.data)))) && _module.__default.ReadsCell($Heap, v_82)) ==> _module.__default.P#canCall(Unbox_Int(read($Heap, v_82, _module.Cell.data))))) && (((((!((v_83 == null)) && _module.__default.ReadsCell($Heap, v_83)) && (v_84 < Unbox_Int(read($Heap, v_82, _module.Cell.data)))) && _module.__default.ReadsCell($Heap, v_82)) && _module.__default.P(Unbox_Int(read($Heap, v_82, _module.Cell.data)))) ==> _module.__default.P#canCall(Unbox_Int(read($Heap, v_83, _module.Cell.data))))) && (_module.__default.Heap($Heap, v_82, v_83, v_84) == (((((!((v_83 == null)) && _module.__default.ReadsCell($Heap, v_83)) && (v_84 < Unbox_Int(read($Heap, v_82, _module.Cell.data)))) && _module.__default.ReadsCell($Heap, v_82)) && _module.__default.P(Unbox_Int(read($Heap, v_82, _module.Cell.data)))) && _module.__default.P(Unbox_Int(read($Heap, v_83, _module.Cell.data))))))));
axiom (forall $h0: Heap, $h1: Heap, v_82: ref, v_83: ref, v_84: int :: { $IsHeapAnchor($h0), $HeapSucc($h0, $h1), _module.__default.Heap($h1, v_82, v_83, v_84) } (((((((($IsGoodHeap($h0) && $IsGoodHeap($h1)) && $IsHeapAnchor($h0)) && $HeapSucc($h0, $h1)) && (v_82 != null)) && ((v_82 == null) || Unbox_Bool(read($h0, v_82, alloc)))) && ((v_83 == null) || Unbox_Bool(read($h0, v_83, alloc)))) && (forall $o: ref :: { $h0[$o] } { $h1[$o] } (((($o != null) && Unbox_Bool(read($h0, $o, alloc))) && (($o == v_82) || ($o == v_83))) ==> ($h0[$o] == $h1[$o])))) ==> ((_module.__default.Heap($h0, v_82, v_83, v_84) == _module.__default.Heap($h1, v_82, v_83, v_84)) && (_module.__default.Heap#canCall($h0, v_82, v_83, v_84) == _module.__default.Heap#canCall($h1, v_82, v_83, v_84)))));
function _module.__default.TwoState($Heap_old: Heap, $Heap: Heap, v_85: ref, v_86: int): bool;
function _module.__default.TwoState#canCall($Heap_old: Heap, $Heap: Heap, v_85: ref, v_86: int): bool;
function _module.__default.TwoState#requires($Heap_old: Heap, $Heap: Heap, v_85: ref, v_86: int): bool;
axiom (forall $Heap_old: Heap, $Heap: Heap, v_85: ref, v_86: int :: { _module.__default.TwoState#requires($Heap_old, $Heap, v_85, v_86) } (_module.__default.TwoState#requires($Heap_old, $Heap, v_85, v_86) == (v_85 != null)));
axiom (forall $Heap_old: Heap, $Heap: Heap, v_85: ref, v_86: int :: { _module.__default.TwoState#requires($Heap_old, $Heap, v_85, v_86) } (_module.__default.TwoState#requires($Heap_old, $Heap, v_85, v_86) ==> _module.__default.TwoState#canCall($Heap_old, $Heap, v_85, v_86)));
axiom (forall $Heap_old: Heap, $Heap: Heap, v_85: ref, v_86: int :: { _module.__default.TwoState($Heap_old, $Heap, v_85, v_86) } ((v_85 != null) ==> _module.__default.TwoState#canCall($Heap_old, $Heap, v_85, v_86)));
axiom (forall $Heap_old: Heap, $Heap: Heap, v_85: ref, v_86: int :: { _module.__default.TwoState($Heap_old, $Heap, v_85, v_86) } (_module.__default.TwoState#canCall($Heap_old, $Heap, v_85, v_86) ==> ((((((v_86 < Unbox_Int(read($Heap_old, v_85, _module.Cell.data))) ==> _module.__default.ReadsCell#canCall($Heap, v_85)) && (((v_86 < Unbox_Int(read($Heap_old, v_85, _module.Cell.data))) && _module.__default.ReadsCell($Heap, v_85)) ==> _module.__default.P#canCall(Unbox_Int(read($Heap, v_85, _module.Cell.data))))) && ((((v_86 < Unbox_Int(read($Heap_old, v_85, _module.Cell.data))) && _module.__default.ReadsCell($Heap, v_85)) && _module.__default.P(Unbox_Int(read($Heap, v_85, _module.Cell.data)))) ==> _module.__default.P#canCall(Unbox_Int(read($Heap_old, v_85, _module.Cell.data))))) && (((((v_86 < Unbox_Int(read($Heap_old, v_85, _module.Cell.data))) && _module.__default.ReadsCell($Heap, v_85)) && _module.__default.P(Unbox_Int(read($Heap, v_85, _module.Cell.data)))) && _module.__default.P(Unbox_Int(read($Heap_old, v_85, _module.Cell.data)))) ==> _module.__default.P#canCall(v_86))) && (_module.__default.TwoState($Heap_old, $Heap, v_85, v_86) == (((((v_86 < Unbox_Int(read($Heap_old, v_85, _module.Cell.data))) && _module.__default.ReadsCell($Heap, v_85)) && _module.__default.P(Unbox_Int(read($Heap, v_85, _module.Cell.data)))) && _module.__default.P(Unbox_Int(read($Heap_old, v_85, _module.Cell.data)))) && _module.__default.P(v_86))))));
function _module.__default.Recursive($ly: LayerType, v_87: int, v_88: int): bool;
function _module.__default.Recursive#canCall(v_87: int, v_88: int): bool;
function _module.__default.Recursive#requires(v_87: int, v_88: int): bool;
axiom (forall v_87: int, v_88: int :: { _module.__default.Recursive#requires(v_87, v_88) } (_module.__default.Recursive#requires(v_87, v_88) == (0 <= v_87)));
axiom (forall v_87: int, v_88: int :: { _module.__default.Recursive#requires(v_87, v_88) } (_module.__default.Recursive#requires(v_87, v_88) ==> _module.__default.Recursive#canCall(v_87, v_88)));
axiom (forall $ly: LayerType, v_87: int, v_88: int :: { _module.__default.Recursive($ly, v_87, v_88) } ((0 <= v_87) ==> _module.__default.Recursive#canCall(v_87, v_88)));
axiom (forall $ly: LayerType, v_87: int, v_88: int :: { _module.__default.Recursive($LS($ly), v_87, v_88) } (_module.__default.Recursive($LS($ly), v_87, v_88) == _module.__default.Recursive($ly, v_87, v_88)));
axiom (forall $ly: LayerType, v_87: int, v_88: int :: { _module.__default.Recursive(AsFuelBottom($ly), v_87, v_88) } (_module.__default.Recursive($ly, v_87, v_88) == _module.__default.Recursive($LZ, v_87, v_88)));
function Comp_77(cc_0: int, cc_1: int, $ly: LayerType): [Box]bool;
axiom (forall cc_0: int, cc_1: int, $ly: LayerType, cx: Box :: { Comp_77(cc_0, cc_1, $ly)[cx] } (Comp_77(cc_0, cc_1, $ly)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < cc_0)) && (cc_1 < Unbox_Int(cx)))));
function Comp_78(cc_0: int, cc_1: int, $ly: LayerType): [Box]bool;
axiom (forall cc_0: int, cc_1: int, $ly: LayerType, cx: Box :: { Comp_78(cc_0, cc_1, $ly)[cx] } (Comp_78(cc_0, cc_1, $ly)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < cc_0)) && (cc_1 < Unbox_Int(cx)))));
function Comp_79(cc_0: int, cc_1: int, $ly: LayerType): [Box]bool;
axiom (forall cc_0: int, cc_1: int, $ly: LayerType, cx: Box :: { Comp_79(cc_0, cc_1, $ly)[cx] } (Comp_79(cc_0, cc_1, $ly)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < cc_0)) && (cc_1 < Unbox_Int(cx)))));
axiom (forall $ly: LayerType, v_87: int, v_88: int :: { _module.__default.Recursive($LS($ly), v_87, v_88) } (_module.__default.Recursive#canCall(v_87, v_88) ==> (((((((_module.__default.P#canCall(v_88) && ((_module.__default.P(v_88) && (LitInt(0) < v_87)) ==> _module.__default.P#canCall(v_87))) && ((((_module.__default.P(v_88) && (LitInt(0) < v_87)) && _module.__default.P(v_87)) && _module.__default.Recursive($ly, (v_87 - 1), v_88)) ==> _module.__default.F#canCall(v_88))) && ((((_module.__default.P(v_88) && (LitInt(0) < v_87)) && _module.__default.P(v_87)) && _module.__default.Recursive($ly, (v_87 - 1), v_88)) ==> _module.__default.P#canCall(_module.__default.F(v_88)))) && ((((((_module.__default.P(v_88) && (LitInt(0) < v_87)) && _module.__default.P(v_87)) && _module.__default.Recursive($ly, (v_87 - 1), v_88)) && _module.__default.P(_module.__default.F(v_88))) && (LitInt(0) < Set#Card(Comp_77(v_87, v_88, $ly)))) ==> _module.__default.F#canCall(v_88))) && (((((((_module.__default.P(v_88) && (LitInt(0) < v_87)) && _module.__default.P(v_87)) && _module.__default.Recursive($ly, (v_87 - 1), v_88)) && _module.__default.P(_module.__default.F(v_88))) && (LitInt(0) < Set#Card(Comp_78(v_87, v_88, $ly)))) && _module.__default.Recursive($ly, (v_87 - 1), _module.__default.F(v_88))) ==> _module.__default.F#canCall(v_87))) && (((((((_module.__default.P(v_88) && (LitInt(0) < v_87)) && _module.__default.P(v_87)) && _module.__default.Recursive($ly, (v_87 - 1), v_88)) && _module.__default.P(_module.__default.F(v_88))) && (LitInt(0) < Set#Card(Comp_78(v_87, v_88, $ly)))) && _module.__default.Recursive($ly, (v_87 - 1), _module.__default.F(v_88))) ==> _module.__default.P#canCall(_module.__default.F(v_87)))) && (_module.__default.Recursive($LS($ly), v_87, v_88) == (((((((_module.__default.P(v_88) && (LitInt(0) < v_87)) && _module.__default.P(v_87)) && _module.__default.Recursive($ly, (v_87 - 1), v_88)) && _module.__default.P(_module.__default.F(v_88))) && (LitInt(0) < Set#Card(Comp_79(v_87, v_88, $ly)))) && _module.__default.Recursive($ly, (v_87 - 1), _module.__default.F(v_88))) && _module.__default.P(_module.__default.F(v_87)))))));
function Comp_80(cc_0: int, cc_1: int, $ly: LayerType): [Box]bool;
axiom (forall cc_0: int, cc_1: int, $ly: LayerType, cx: Box :: { Comp_80(cc_0, cc_1, $ly)[cx] } (Comp_80(cc_0, cc_1, $ly)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < cc_0)) && (cc_1 < Unbox_Int(cx)))));
axiom (forall $ly: LayerType, v_87: int, v_88: int :: {:weight 3} { _module.__default.Recursive($LS($ly), LitInt(v_87), v_88) } (_module.__default.Recursive#canCall(LitInt(v_87), v_88) ==> (_module.__default.Recursive($LS($ly), LitInt(v_87), v_88) == (((((((_module.__default.P(v_88) && (LitInt(0) < LitInt(v_87))) && _module.__default.P(LitInt(v_87))) && _module.__default.Recursive($LS($ly), LitInt((v_87 - 1)), LitInt(v_88))) && _module.__default.P(_module.__default.F(v_88))) && (LitInt(0) < Set#Card(Comp_80(LitInt(v_87), v_88, $ly)))) && _module.__default.Recursive($LS($ly), LitInt((v_87 - 1)), LitInt(_module.__default.F(v_88)))) && _module.__default.P(_module.__default.F(LitInt(v_87)))))));
function Comp_81(cc_0: int, cc_1: int): [Box]bool;
axiom (forall cc_0: int, cc_1: int, cx: Box :: { Comp_81(cc_0, cc_1)[cx] } (Comp_81(cc_0, cc_1)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < cc_0)) && (cc_1 < Unbox_Int(cx)))));
function Comp_82(cc_0: int, cc_1: int): [Box]bool;
axiom (forall cc_0: int, cc_1: int, cx: Box :: { Comp_82(cc_0, cc_1)[cx] } (Comp_82(cc_0, cc_1)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < cc_0)) && (cc_1 < Unbox_Int(cx)))));
function Comp_83(cc_0: int, cc_1: int): [Box]bool;
axiom (forall cc_0: int, cc_1: int, cx: Box :: { Comp_83(cc_0, cc_1)[cx] } (Comp_83(cc_0, cc_1)[cx] <==> (((LitInt(0) <= Unbox_Int(cx)) && (Unbox_Int(cx) < cc_0)) && (cc_1 < Unbox_Int(cx)))));
function _module.__default.Even($ly: LayerType, v_89: int): bool;
function _module.__default.Even#canCall(v_89: int): bool;
function _module.__default.Even#requires(v_89: int): bool;
axiom (forall v_89: int :: { _module.__default.Even#requires(v_89) } (_module.__default.Even#requires(v_89) == (0 <= v_89)));
axiom (forall v_89: int :: { _module.__default.Even#requires(v_89) } (_module.__default.Even#requires(v_89) ==> _module.__default.Even#canCall(v_89)));
axiom (forall $ly: LayerType, v_89: int :: { _module.__default.Even($ly, v_89) } ((0 <= v_89) ==> _module.__default.Even#canCall(v_89)));
axiom (forall $ly: LayerType, v_89: int :: { _module.__default.Even($LS($ly), v_89) } (_module.__default.Even($LS($ly), v_89) == _module.__default.Even($ly, v_89)));
axiom (forall $ly: LayerType, v_89: int :: { _module.__default.Even(AsFuelBottom($ly), v_89) } (_module.__default.Even($ly, v_89) == _module.__default.Even($LZ, v_89)));
axiom (forall $ly: LayerType, v_89: int :: { _module.__default.Even($LS($ly), v_89) } (_module.__default.Even#canCall(v_89) ==> (((((!((v_89 == LitInt(0))) && (LitInt(1) < v_89)) ==> _module.__default.P#canCall(v_89)) && ((!((v_89 == LitInt(0))) && (((LitInt(1) < v_89) && _module.__default.P(v_89)) && !(_module.__default.Odd($ly, (v_89 - 1))))) ==> _module.__default.F#canCall(v_89))) && ((!((v_89 == LitInt(0))) && (((LitInt(1) < v_89) && _module.__default.P(v_89)) && !(_module.__default.Odd($ly, (v_89 - 1))))) ==> _module.__default.P#canCall(_module.__default.F(v_89)))) && (_module.__default.Even($LS($ly), v_89) == ((v_89 == LitInt(0)) || ((((LitInt(1) < v_89) && _module.__default.P(v_89)) && !(_module.__default.Odd($ly, (v_89 - 1)))) && _module.__default.P(_module.__default.F(v_89))))))));
axiom (forall $ly: LayerType, v_89: int :: {:weight 3} { _module.__default.Even($LS($ly), LitInt(v_89)) } (_module.__default.Even#canCall(LitInt(v_89)) ==> (_module.__default.Even($LS($ly), LitInt(v_89)) == ((LitInt(v_89) == LitInt(0)) || ((((LitInt(1) < LitInt(v_89)) && _module.__default.P(LitInt(v_89))) && !(_module.__default.Odd($LS($ly), LitInt((v_89 - 1))))) && _module.__default.P(_module.__default.F(LitInt(v_89))))))));
function _module.__default.Odd($ly: LayerType, v_90: int): bool;
function _module.__default.Odd#canCall(v_90: int): bool;
function _module.__default.Odd#requires(v_90: int): bool;
axiom (forall v_90: int :: { _module.__default.Odd#requires(v_90) } (_module.__default.Odd#requires(v_90) == (0 <= v_90)));
axiom (forall v_90: int :: { _module.__default.Odd#requires(v_90) } (_module.__default.Odd#requires(v_90) ==> _module.__default.Odd#canCall(v_90)));
axiom (forall $ly: LayerType, v_90: int :: { _module.__default.Odd($ly, v_90) } ((0 <= v_90) ==> _module.__default.Odd#canCall(v_90)));
axiom (forall $ly: LayerType, v_90: int :: { _module.__default.Odd($LS($ly), v_90) } (_module.__default.Odd($LS($ly), v_90) == _module.__default.Odd($ly, v_90)));
axiom (forall $ly: LayerType, v_90: int :: { _module.__default.Odd(AsFuelBottom($ly), v_90) } (_module.__default.Odd($ly, v_90) == _module.__default.Odd($LZ, v_90)));
axiom (forall $ly: LayerType, v_90: int :: { _module.__default.Odd($LS($ly), v_90) } (_module.__default.Odd#canCall(v_90) ==> (((((LitInt(0) < v_90) ==> _module.__default.P#canCall(v_90)) && ((((LitInt(0) < v_90) && _module.__default.P(v_90)) && _module.__default.Even($ly, (v_90 - 1))) ==> _module.__default.F#canCall(v_90))) && ((((LitInt(0) < v_90) && _module.__default.P(v_90)) && _module.__default.Even($ly, (v_90 - 1))) ==> _module.__default.P#canCall(_module.__default.F(v_90)))) && (_module.__default.Odd($LS($ly), v_90) == ((((LitInt(0) < v_90) && _module.__default.P(v_90)) && _module.__default.Even($ly, (v_90 - 1))) && _module.__default.P(_module.__default.F(v_90)))))));
axiom (forall $ly: LayerType, v_90: int :: {:weight 3} { _module.__default.Odd($LS($ly), LitInt(v_90)) } (_module.__default.Odd#canCall(LitInt(v_90)) ==> (_module.__default.Odd($LS($ly), LitInt(v_90)) == ((((LitInt(0) < LitInt(v_90)) && _module.__default.P(LitInt(v_90))) && _module.__default.Even($LS($ly), LitInt((v_90 - 1)))) && _module.__default.P(_module.__default.F(LitInt(v_90)))))));
function _module.__default.CallsRecursive(v_91: int, v_92: int): bool;
function _module.__default.CallsRecursive#canCall(v_91: int, v_92: int): bool;
function _module.__default.CallsRecursive#requires(v_91: int, v_92: int): bool;
axiom (forall v_91: int, v_92: int :: { _module.__default.CallsRecursive#requires(v_91, v_92) } (_module.__default.CallsRecursive#requires(v_91, v_92) == (0 <= v_91)));
axiom (forall v_91: int, v_92: int :: { _module.__default.CallsRecursive#requires(v_91, v_92) } (_module.__default.CallsRecursive#requires(v_91, v_92) ==> _module.__default.CallsRecursive#canCall(v_91, v_92)));
axiom (forall v_91: int, v_92: int :: { _module.__default.CallsRecursive(v_91, v_92) } ((0 <= v_91) ==> _module.__default.CallsRecursive#canCall(v_91, v_92)));
axiom (forall v_91: int, v_92: int :: { _module.__default.CallsRecursive(v_91, v_92) } (_module.__default.CallsRecursive#canCall(v_91, v_92) ==> (((((_module.__default.Even#canCall(v_91) && (_module.__default.Even($LS($LZ), v_91) ==> _module.__default.P#canCall(v_92))) && ((_module.__default.Even($LS($LZ), v_91) && _module.__default.P(v_92)) ==> _module.__default.Odd#canCall(v_91))) && (((_module.__default.Even($LS($LZ), v_91) && _module.__default.P(v_92)) && _module.__default.Odd($LS($LZ), v_91)) ==> _module.__default.F#canCall(v_92))) && (((_module.__default.Even($LS($LZ), v_91) && _module.__default.P(v_92)) && _module.__default.Odd($LS($LZ), v_91)) ==> _module.__default.P#canCall(_module.__default.F(v_92)))) && (_module.__default.CallsRecursive(v_91, v_92) == (((_module.__default.Even($LS($LZ), v_91) && _module.__default.P(v_92)) && _module.__default.Odd($LS($LZ), v_91)) && _module.__default.P(_module.__default.F(v_92)))))));
axiom (forall v_91: int, v_92: int :: {:weight 3} { _module.__default.CallsRecursive(LitInt(v_91), LitInt(v_92)) } (_module.__default.CallsRecursive#canCall(LitInt(v_91), LitInt(v_92)) ==> (_module.__default.CallsRecursive(LitInt(v_91), LitInt(v_92)) == (((_module.__default.Even($LS($LZ), LitInt(v_91)) && _module.__default.P(LitInt(v_92))) && _module.__default.Odd($LS($LZ), LitInt(v_91))) && _module.__default.P(_module.__default.F(LitInt(v_92)))))));
function $T_Seq($a0: int): int;

procedure {:verboseName "ReadsCell (well-formedness)"} CheckWellformed$$_module.__default.ReadsCell($Heap: Heap, v_6: ref)
{
  var res_5: bool;
  assume $IsGoodHeap($Heap);
  assume $IsHeapAnchor($Heap);
  assume (v_6 != null);
  assume (dtype(v_6) == 0);
  assume ((v_6 == null) || Unbox_Bool(read($Heap, v_6, alloc)));
  assert {:msg "target object might be null"} (v_6 != null);
  assert {:msg "insufficient reads clause to read field"} (v_6 == v_6);
  res_5 := (LitInt(0) < Unbox_Int(read($Heap, v_6, _module.Cell.data)));
}

procedure {:verboseName "AndCalls (well-formedness)"} CheckWellformed$$_module.__default.AndCalls(v_7: int, v_8: int)
{
  var res_6: bool;
  assert {:msg "function precondition could not be proved"} (((_module.__default.P(v_7) && _module.__default.P(v_8)) && (LitInt(0) < v_7)) ==> _module.__default.Q#requires(v_7, v_8));
  res_6 := (((((_module.__default.P(v_7) && _module.__default.P(v_8)) && (LitInt(0) < v_7)) && _module.__default.Q(v_7, v_8)) && (v_8 < _module.__default.F(v_7))) && _module.__default.P(_module.__default.F(v_8)));
}

procedure {:verboseName "OrCalls (well-formedness)"} CheckWellformed$$_module.__default.OrCalls(v_9: int, v_10: int)
{
  var res_7: bool;
  assert {:msg "function precondition could not be proved"} (!(((_module.__default.P(v_9) || _module.__default.P(v_10)) || (v_9 <= LitInt(0)))) ==> _module.__default.Q#requires(v_9, v_10));
  res_7 := (((((_module.__default.P(v_9) || _module.__default.P(v_10)) || (v_9 <= LitInt(0))) || _module.__default.Q(v_9, v_10)) || (v_10 < _module.__default.F(v_9))) || _module.__default.P(_module.__default.F(v_10)));
}

procedure {:verboseName "ImpliesRight (well-formedness)"} CheckWellformed$$_module.__default.ImpliesRight(v_11: int, v_12: int)
{
  var res_8: bool;
  assert {:msg "function precondition could not be proved"} ((LitInt(0) < v_11) ==> (_module.__default.P(v_12) ==> _module.__default.Q#requires(v_11, v_12)));
  res_8 := ((LitInt(0) < v_11) ==> (_module.__default.P(v_12) ==> (_module.__default.Q(v_11, v_12) ==> _module.__default.P(_module.__default.F(v_11)))));
}

procedure {:verboseName "TwoComps (well-formedness)"} CheckWellformed$$_module.__default.TwoComps(v_44: int, v_45: int)
{
  var res_24: bool;
  assert {:msg "element may not be in domain"} (((LitInt(0) < Set#Card(Comp_41(v_44))) && _module.__default.P(v_44)) ==> Map#Domain(Comp_42(v_45))[Box_Int(LitInt(3))]);
  res_24 := (((((LitInt(0) < Set#Card(Comp_47(v_44))) && _module.__default.P(v_44)) && (LitInt(0) < Unbox_Int(Map#Elements(Comp_48(v_45))[Box_Int(LitInt(3))]))) && _module.__default.P(v_45)) && _module.__default.P(_module.__default.F(v_44)));
}

procedure {:verboseName "SeqComp (well-formedness)"} CheckWellformed$$_module.__default.SeqComp(v_46: int, v_47: int)
{
  var res_25: bool;
  assert {:msg "seq length might be negative"} (_module.__default.P(v_46) ==> (0 <= LitInt(5)));
  assert {:msg "function precondition could not be proved"} (_module.__default.P(v_46) ==> (forall $seq_i: int :: (((0 <= $seq_i) && ($seq_i < LitInt(5))) ==> Requires#1(LambdaHandle_50(v_46), Box_Int($seq_i)))));
  assert {:msg "index out of range"} (_module.__default.P(v_46) ==> ((0 <= LitInt(2)) && (LitInt(2) < Seq#Length(SeqGen_49(LitInt(5), v_46)))));
  res_25 := (((_module.__default.P(v_46) && (LitInt(0) < Unbox_Int(Seq#Index(SeqGen_49(LitInt(5), v_46), LitInt(2))))) && _module.__default.P(v_47)) && _module.__default.P(_module.__default.F(v_46)));
}

procedure {:verboseName "LambdaMiddle (well-formedness)"} CheckWellformed$$_module.__default.LambdaMiddle(v_48: int, v_49: int)
{
  var res_26: bool;
  assert {:msg "function precondition could not be proved"} (_module.__default.P(v_48) ==> Requires#1(LambdaHandle_51(v_48), Box_Int(LitInt(3))));
  assert {:msg "insufficient reads clause to invoke function"} (_module.__default.P(v_48) ==> (forall $o: ref :: { Reads#1(LambdaHandle_51(v_48), Box_Int(LitInt(3)))[Box_Ref($o)] } ((Reads#1(LambdaHandle_51(v_48), Box_Int(LitInt(3)))[Box_Ref($o)] && ($o != null)) ==> false)));
  res_26 := (((_module.__default.P(v_48) && (LitInt(0) < Unbox_Int(Apply#1(LambdaHandle_51(v_48), Box_Int(LitInt(3)))))) && _module.__default.P(v_49)) && _module.__default.P(_module.__default.F(v_48)));
}

procedure {:verboseName "LetComp (well-formedness)"} CheckWellformed$$_module.__default.LetComp(v_62: int, v_63: int)
{
  var res_32: bool;
  assert {:msg "value might not satisfy type 'nat'"} (_module.__default.P(v_62) ==> (0 <= Set#Card(Comp_57(v_62))));
  res_32 := (((_module.__default.P(v_62) && (var let_107 := Set#Card(Comp_60(v_62)); (((LitInt(0) < let_107) && _module.__default.P(let_107)) && _module.__default.P(v_63)))) && _module.__default.P(v_63)) && _module.__default.P(_module.__default.F(v_63)));
}

procedure {:verboseName "SuchThatFirst (well-formedness)"} CheckWellformed$$_module.__default.SuchThatFirst(v_64: int, v_65: int)
{
  var res_33: bool;
  assert {:msg "cannot establish the existence of LHS values that satisfy the such-that predicate"} ((v_64 < (v_64 + 1)) || ((v_64 < 0) || (exists wst_108: int :: (v_64 < wst_108))));
  res_33 := (((_module.__default.P(LetST_68(v_64)) && _module.__default.P(v_64)) && _module.__default.P(v_65)) && _module.__default.P(_module.__default.F(v_64)));
}

procedure {:verboseName "SuchThatMiddle (well-formedness)"} CheckWellformed$$_module.__default.SuchThatMiddle(v_66: int, v_67: int)
{
  var res_34: bool;
  assert {:msg "cannot establish the existence of LHS values that satisfy the such-that predicate"} (!(_module.__default.P(v_66)) ==> ((v_66 < (v_66 + 1)) || ((v_66 < 0) || (exists wst_109: int :: (v_66 < wst_109)))));
  res_34 := ((((_module.__default.P(v_66) || _module.__default.P(LetST_76(v_66))) || _module.__default.P(v_67)) || _module.__default.P(_module.__default.F(v_66))) || _module.__default.P(_module.__default.F(v_67)));
}

procedure {:verboseName "BoundFirst (well-formedness)"} CheckWellformed$$_module.__default.BoundFirst(v_68: Seq, v_69: int, v_70: int)
{
  var res_35: bool;
  assert {:msg "index out of range"} (forall wq_110: int :: ((((((LitInt(0) <= wq_110) && (wq_110 < Seq#Length(v_68))) && _module.__default.P(v_69)) && _module.__default.P(v_70)) && _module.__default.P(_module.__default.F(v_69))) ==> ((0 <= wq_110) && (wq_110 < Seq#Length(v_68)))));
  res_35 := (forall q_110: int :: { Seq#Index(v_68, q_110) } ((((((LitInt(0) <= q_110) && (q_110 < Seq#Length(v_68))) && _module.__default.P(v_69)) && _module.__default.P(v_70)) && _module.__default.P(_module.__default.F(v_69))) ==> _module.__default.P(Unbox_Int(Seq#Index(v_68, q_110)))));
}

procedure {:verboseName "BoundMiddle (well-formedness)"} CheckWellformed$$_module.__default.BoundMiddle(v_71: Seq, v_72: int, v_73: int)
{
  var res_36: bool;
  assert {:msg "index out of range"} (forall wq_111: int :: ((((_module.__default.P(v_72) && _module.__default.P(v_73)) && (v_73 < v_72)) && ((LitInt(0) <= wq_111) && (wq_111 < Seq#Length(v_71)))) ==> ((0 <= wq_111) && (wq_111 < Seq#Length(v_71)))));
  res_36 := (exists q_111: int :: { Seq#Index(v_71, q_111) } ((((((_module.__default.P(v_72) && _module.__default.P(v_73)) && (v_73 < v_72)) && ((LitInt(0) <= q_111) && (q_111 < Seq#Length(v_71)))) && _module.__default.P(Unbox_Int(Seq#Index(v_71, q_111)))) && _module.__default.P(_module.__default.F(v_72))) && _module.__default.P(_module.__default.F(v_73))));
}

procedure {:verboseName "BoundLet (well-formedness)"} CheckWellformed$$_module.__default.BoundLet(v_77: Seq, v_78: int, v_79: int)
{
  var res_38: bool;
  assert {:msg "index out of range"} (forall wq_113: int :: (((LitInt(0) <= wq_113) && (wq_113 < Seq#Length(v_77))) ==> ((0 <= wq_113) && (wq_113 < Seq#Length(v_77)))));
  res_38 := (forall q_113: int :: { Seq#Index(v_77, q_113) } (((LitInt(0) <= q_113) && (q_113 < Seq#Length(v_77))) ==> (var let_114 := Unbox_Int(Seq#Index(v_77, q_113)), let_115 := _module.__default.F(v_78); (((((v_79 < v_78) && _module.__default.P(let_115)) && _module.__default.P(v_79)) && _module.__default.P(let_114)) && _module.__default.P(v_78)))));
}

procedure {:verboseName "Heap (well-formedness)"} CheckWellformed$$_module.__default.Heap($Heap: Heap, v_82: ref, v_83: ref, v_84: int)
{
  var res_40: bool;
  assume $IsGoodHeap($Heap);
  assume $IsHeapAnchor($Heap);
  assume (v_82 != null);
  assume (dtype(v_82) == 0);
  assume ((v_82 == null) || Unbox_Bool(read($Heap, v_82, alloc)));
  assume ((v_83 != null) ==> (dtype(v_83) == 0));
  assume ((v_83 == null) || Unbox_Bool(read($Heap, v_83, alloc)));
  assert {:msg "argument could not be proved to be allocated in the state in which the function is invoked"} (!((v_83 == null)) ==> ((v_83 == null) || Unbox_Bool(read($Heap, v_83, alloc))));
  assert {:msg "argument might not satisfy parameter type 'Cell'"} (!((v_83 == null)) ==> (v_83 != null));
  assert {:msg "target object might be null"} ((!((v_83 == null)) && _module.__default.ReadsCell($Heap, v_83)) ==> (v_82 != null));
  assert {:msg "insufficient reads clause to read field"} ((!((v_83 == null)) && _module.__default.ReadsCell($Heap, v_83)) ==> ((v_82 == v_82) || (v_82 == v_83)));
  assert {:msg "argument could not be proved to be allocated in the state in which the function is invoked"} (((!((v_83 == null)) && _module.__default.ReadsCell($Heap, v_83)) && (v_84 < Unbox_Int(read($Heap, v_82, _module.Cell.data)))) ==> ((v_82 == null) || Unbox_Bool(read($Heap, v_82, alloc))));
  assert {:msg "argument might not satisfy parameter type 'Cell'"} (((!((v_83 == null)) && _module.__default.ReadsCell($Heap, v_83)) && (v_84 < Unbox_Int(read($Heap, v_82, _module.Cell.data)))) ==> (v_82 != null));
  assert {:msg "target object might be null"} ((((!((v_83 == null)) && _module.__default.ReadsCell($Heap, v_83)) && (v_84 < Unbox_Int(read($Heap, v_82, _module.Cell.data)))) && _module.__default.ReadsCell($Heap, v_82)) ==> (v_82 != null));
  assert {:msg "insufficient reads clause to read field"} ((((!((v_83 == null)) && _module.__default.ReadsCell($Heap, v_83)) && (v_84 < Unbox_Int(read($Heap, v_82, _module.Cell.data)))) && _module.__default.ReadsCell($Heap, v_82)) ==> ((v_82 == v_82) || (v_82 == v_83)));
  assert {:msg "target object might be null"} (((((!((v_83 == null)) && _module.__default.ReadsCell($Heap, v_83)) && (v_84 < Unbox_Int(read($Heap, v_82, _module.Cell.data)))) && _module.__default.ReadsCell($Heap, v_82)) && _module.__default.P(Unbox_Int(read($Heap, v_82, _module.Cell.data)))) ==> (v_83 != null));
  assert {:msg "insufficient reads clause to read field"} (((((!((v_83 == null)) && _module.__default.ReadsCell($Heap, v_83)) && (v_84 < Unbox_Int(read($Heap, v_82, _module.Cell.data)))) && _module.__default.ReadsCell($Heap, v_82)) && _module.__default.P(Unbox_Int(read($Heap, v_82, _module.Cell.data)))) ==> ((v_83 == v_82) || (v_83 == v_83)));
  res_40 := (((((!((v_83 == null)) && _module.__default.ReadsCell($Heap, v_83)) && (v_84 < Unbox_Int(read($Heap, v_82, _module.Cell.data)))) && _module.__default.ReadsCell($Heap, v_82)) && _module.__default.P(Unbox_Int(read($Heap, v_82, _module.Cell.data)))) && _module.__default.P(Unbox_Int(read($Heap, v_83, _module.Cell.data))));
}

procedure {:verboseName "TwoState (well-formedness)"} CheckWellformed$$_module.__default.TwoState($Heap_old: Heap, $Heap: Heap, v_85: ref, v_86: int)
{
  var res_41: bool;
  assume $IsGoodHeap($Heap_old);
  assume $IsGoodHeap($Heap);
  assume $HeapSucc($Heap_old, $Heap);
  assume $IsHeapAnchor($Heap);
  assume (v_85 != null);
  assume (dtype(v_85) == 0);
  assume ((v_85 == null) || Unbox_Bool(read($Heap, v_85, alloc)));
  assume ((v_85 == null) || Unbox_Bool(read($Heap_old, v_85, alloc)));
  assert {:msg "target object might be null"} (v_85 != null);
  assert {:msg "target object might not be allocated in the old state"} ((v_85 == null) || Unbox_Bool(read($Heap_old, v_85, alloc)));
  assert {:msg "argument could not be proved to be allocated in the state in which the function is invoked"} ((v_86 < Unbox_Int(read($Heap_old, v_85, _module.Cell.data))) ==> ((v_85 == null) || Unbox_Bool(read($Heap, v_85, alloc))));
  assert {:msg "argument might not satisfy parameter type 'Cell'"} ((v_86 < Unbox_Int(read($Heap_old, v_85, _module.Cell.data))) ==> (v_85 != null));
  assert {:msg "target object might be null"} (((v_86 < Unbox_Int(read($Heap_old, v_85, _module.Cell.data))) && _module.__default.ReadsCell($Heap, v_85)) ==> (v_85 != null));
  assert {:msg "insufficient reads clause to read field"} (((v_86 < Unbox_Int(read($Heap_old, v_85, _module.Cell.data))) && _module.__default.ReadsCell($Heap, v_85)) ==> (v_85 == v_85));
  assert {:msg "target object might be null"} ((((v_86 < Unbox_Int(read($Heap_old, v_85, _module.Cell.data))) && _module.__default.ReadsCell($Heap, v_85)) && _module.__default.P(Unbox_Int(read($Heap, v_85, _module.Cell.data)))) ==> (v_85 != null));
  assert {:msg "target object might not be allocated in the old state"} ((((v_86 < Unbox_Int(read($Heap_old, v_85, _module.Cell.data))) && _module.__default.ReadsCell($Heap, v_85)) && _module.__default.P(Unbox_Int(read($Heap, v_85, _module.Cell.data)))) ==> ((v_85 == null) || Unbox_Bool(read($Heap_old, v_85, alloc))));
  res_41 := (((((v_86 < Unbox_Int(read($Heap_old, v_85, _module.Cell.data))) && _module.__default.ReadsCell($Heap, v_85)) && _module.__default.P(Unbox_Int(read($Heap, v_85, _module.Cell.data)))) && _module.__default.P(Unbox_Int(read($Heap_old, v_85, _module.Cell.data)))) && _module.__default.P(v_86));
}

procedure {:verboseName "Recursive (well-formedness)"} CheckWellformed$$_module.__default.Recursive(v_87: int, v_88: int)
{
  var res_42: bool;
  assume (0 <= v_87);
  assert {:msg "argument might not satisfy parameter type 'nat'"} (((_module.__default.P(v_88) && (LitInt(0) < v_87)) && _module.__default.P(v_87)) ==> (0 <= (v_87 - 1)));
  assert {:msg "decreases expression might not decrease"} (((_module.__default.P(v_88) && (LitInt(0) < v_87)) && _module.__default.P(v_87)) ==> (((0 <= v_87) && ((v_87 - 1) < v_87)) || (((v_87 - 1) == v_87) && false)));
  assert {:msg "argument might not satisfy parameter type 'nat'"} ((((((_module.__default.P(v_88) && (LitInt(0) < v_87)) && _module.__default.P(v_87)) && _module.__default.Recursive($LS($LZ), (v_87 - 1), v_88)) && _module.__default.P(_module.__default.F(v_88))) && (LitInt(0) < Set#Card(Comp_81(v_87, v_88)))) ==> (0 <= (v_87 - 1)));
  assert {:msg "decreases expression might not decrease"} ((((((_module.__default.P(v_88) && (LitInt(0) < v_87)) && _module.__default.P(v_87)) && _module.__default.Recursive($LS($LZ), (v_87 - 1), v_88)) && _module.__default.P(_module.__default.F(v_88))) && (LitInt(0) < Set#Card(Comp_81(v_87, v_88)))) ==> (((0 <= v_87) && ((v_87 - 1) < v_87)) || (((v_87 - 1) == v_87) && false)));
  res_42 := (((((((_module.__default.P(v_88) && (LitInt(0) < v_87)) && _module.__default.P(v_87)) && _module.__default.Recursive($LZ, (v_87 - 1), v_88)) && _module.__default.P(_module.__default.F(v_88))) && (LitInt(0) < Set#Card(Comp_83(v_87, v_88)))) && _module.__default.Recursive($LZ, (v_87 - 1), _module.__default.F(v_88))) && _module.__default.P(_module.__default.F(v_87)));
}

procedure {:verboseName "Even (well-formedness)"} CheckWellformed$$_module.__default.Even(v_89: int)
{
  var res_43: bool;
  assume (0 <= v_89);
  assert {:msg "argument might not satisfy parameter type 'nat'"} (!((v_89 == LitInt(0))) ==> (((LitInt(1) < v_89) && _module.__default.P(v_89)) ==> (0 <= (v_89 - 1))));
  assert {:msg "decreases expression might not decrease"} (!((v_89 == LitInt(0))) ==> (((LitInt(1) < v_89) && _module.__default.P(v_89)) ==> (((0 <= v_89) && ((v_89 - 1) < v_89)) || (((v_89 - 1) == v_89) && false))));
  res_43 := ((v_89 == LitInt(0)) || ((((LitInt(1) < v_89) && _module.__default.P(v_89)) && !(_module.__default.Odd($LZ, (v_89 - 1)))) && _module.__default.P(_module.__default.F(v_89))));
}

procedure {:verboseName "Odd (well-formedness)"} CheckWellformed$$_module.__default.Odd(v_90: int)
{
  var res_44: bool;
  assume (0 <= v_90);
  assert {:msg "argument might not satisfy parameter type 'nat'"} (((LitInt(0) < v_90) && _module.__default.P(v_90)) ==> (0 <= (v_90 - 1)));
  assert {:msg "decreases expression might not decrease"} (((LitInt(0) < v_90) && _module.__default.P(v_90)) ==> (((0 <= v_90) && ((v_90 - 1) < v_90)) || (((v_90 - 1) == v_90) && false)));
  res_44 := ((((LitInt(0) < v_90) && _module.__default.P(v_90)) && _module.__default.Even($LZ, (v_90 - 1))) && _module.__default.P(_module.__default.F(v_90)));
}

procedure {:verboseName "CallsRecursive (well-formedness)"} CheckWellformed$$_module.__default.CallsRecursive(v_91: int, v_92: int)
{
  var res_45: bool;
  assume (0 <= v_91);
  assert {:msg "argument might not satisfy parameter type 'nat'"} (0 <= v_91);
  assert {:msg "argument might not satisfy parameter type 'nat'"} ((_module.__default.Even($LS($LZ), v_91) && _module.__default.P(v_92)) ==> (0 <= v_91));
  res_45 := (((_module.__default.Even($LS($LZ), v_91) && _module.__default.P(v_92)) && _module.__default.Odd($LS($LZ), v_91)) && _module.__default.P(_module.__default.F(v_92)));
}
