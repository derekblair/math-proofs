import URMCanonRoot

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Selector
open Assembly Routing KeyBits KeyBits.Canon
variable {V : Type} {v w m h j : ℕ}

/-- Write the smaller endpoint first, using the same ordering as
the input layout. Any injective vertex code suffices. -/
def edgeField [LinearOrder V] (p : BitField V v) : BitField (Sym2 V) (v+v) :=
  (p.pair p).via (fun e : Sym2 V => ofLex (edgeKey e)) (by
    intro e f eq
    exact edgeKey_injective (congrArg toLex eq))

/-- Compare the address with every position, even when the enable
bit is clear. An inactive address need not have a reserved code. -/
def decodeBank (xs : Fin m → Bus w) (enabled : Bool) (x : Bus w) : Output (Bus m) :=
  let test := fun i => checkField (inferInstance : LinearOrder (Fin w)) (xs i) x
  ⟨fun i => enabled && (test i).value,∑ i, ((test i).gates+1)⟩

theorem decodeBank_gates (xs : Fin m → Bus w) (enabled : Bool) (x : Bus w) :
    (decodeBank xs enabled x).gates = m*(2*w+2) := by
  simp only [decodeBank,checkField_gates,Fintype.card_fin,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,Nat.cast_id]
  ring

theorem decodeBank_off (xs : Fin m → Bus w) (x : Bus w) :
    (decodeBank xs false x).value = zero m := by
  funext i
  simp [decodeBank,zero]

theorem decodeBank_on {α : Type} [DecidableEq α] (p : BitField α w)
    (xs : Fin m → α) (x : α) :
    (decodeBank (fun i => p.bits (xs i)) true (p.bits x)).value =
      fun i => decide (xs i = x) := by
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [decodeBank,Bool.true_and,checkField_iff,decide_eq_true_eq]
  exact ⟨fun h => p.inj (funext h),fun e => congrFun (congrArg p.bits e)⟩

theorem decode_edges [DecidableEq V] (p : BitField (Sym2 V) w) (es : Fin m → Sym2 V)
    (e : Sym2 V) :
    (decodeBank (fun i => p.bits (es i)) true (p.bits e)).value = selectors es e :=
  decodeBank_on p es e

def indices (h j : ℕ) : Fin j → Bus h := fun i => digits h i.val

theorem decode_regs (fit : j ≤ 2^h) (i : Fin j) :
    (decodeBank (indices h j) true (digits h i.val)).value = hot i :=
  decodeBank_on (small h j fit) id i

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Selector
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Selector.decodeBank_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Selector.decodeBank_off
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Selector.decodeBank_on
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Selector.decode_edges
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Selector.decode_regs
