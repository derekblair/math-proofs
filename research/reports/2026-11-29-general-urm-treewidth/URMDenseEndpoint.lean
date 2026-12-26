import URMDenseTotal

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense
open KeyBits Routing Finset
variable {V : Type} [LinearOrder V] [Fintype V]

def vertexIndex (v : V) : Fin (univ : Finset V).card :=
  ((univ : Finset V).orderIsoOfFin rfl).symm ⟨v,mem_univ v⟩

theorem vertexIndex_le (x y : V) : vertexIndex x ≤ vertexIndex y ↔ x ≤ y :=
  ((univ : Finset V).orderIsoOfFin rfl).symm.le_iff_le

def vertexLog (V : Type) [Fintype V] := Nat.log 2 (Fintype.card V)

def vertexCode (V : Type) [LinearOrder V] [Fintype V] : BitField V (vertexLog V + 1) :=
  let d := (univ : Finset V).card
  let fit : d ≤ 2^(vertexLog V + 1) := by
    unfold d vertexLog
    rw [card_univ]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  (small (vertexLog V+1) d fit).via vertexIndex (by
    intro x y eq
    exact le_antisymm ((vertexIndex_le x y).mp eq.le) ((vertexIndex_le y x).mp eq.ge))

theorem vertexCode_value (v : V) :
    number (vertexLog V+1) ((vertexCode V).bits v) = (vertexIndex v).val := by
  have h := (vertexIndex v).isLt
  have cap : (univ : Finset V).card ≤ 2^(vertexLog V+1) := by
    rw [card_univ]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Fintype.card V)).le
  exact number_digits (vertexLog V+1) (vertexIndex v).val (h.trans_le cap)

/-- Put the smaller endpoint first. The carry test and one switch
on the whole pair also cover repeated endpoints. -/
def orient (k : ℕ) (x y : Bus (k+1)) : Output (Bus ((k+1)+(k+1))) :=
  let s := wins k y x
  let z := selectBus _ s.value (concatenate x y) (concatenate y x)
  ⟨z.value,s.gates+z.gates⟩

theorem orient_gates (k : ℕ) (x y : Bus (k+1)) :
    (orient k x y).gates = 12*(k+1) := by
  simp only [orient,wins_gates,selectBus]
  ring

theorem wins_vertex (x y : V) :
    (wins (vertexLog V) ((vertexCode V).bits y) ((vertexCode V).bits x)).value = true ↔
      x ≤ y := by
  have top (a b : ℤ) : a = max a b ↔ b ≤ a :=
    ⟨fun h => (le_max_right a b).trans h.ge,fun h => (max_eq_left h).symm⟩
  rw [wins_spec,decide_eq_true_eq,top,← vertexIndex_le x y]
  unfold score
  rw [vertexCode_value,vertexCode_value]
  omega

theorem orient_value (x y : V) :
    (orient (vertexLog V) ((vertexCode V).bits x) ((vertexCode V).bits y)).value =
      (Selector.edgeField (vertexCode V)).bits s(x,y) := by
  let f := (vertexCode V).bits
  change _ = concatenate (f (min x y)) (f (max x y))
  simp only [orient,selectBus_spec,wins_vertex]
  by_cases h : x ≤ y
  · rw [if_pos h,min_eq_left h,max_eq_right h]
  · have le := (lt_of_not_ge h).le
    rw [if_neg h,min_eq_right le,max_eq_left le]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense.vertexIndex_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense.vertexCode_value
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense.orient_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense.wins_vertex
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense.orient_value
