import URMKeyBitsEquality

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon
open Routing
variable {b n m : ℕ}

/-- Break a row payload into fields of raw wires. No operation needs a
vertex of an empty type or a proof of validity for arbitrary bits. -/
abbrev Pins (b n m : ℕ) :=
  (Fin b → Bus 1) × (Fin b → Bus 1) ×
  (Fin m → Bus (fieldWidth b n m + fieldWidth b n m)) ×
  (Fin m → Bus 1) × (Fin (b+m) → Bus (fieldWidth b n m))

def layout (b n m : ℕ) : Layout (Pins b n m) (rowWidth b n m) :=
  let w := fieldWidth b n m
  let mask := (raw 1).vector b
  mask.pair (mask.pair (((raw (w+w)).vector m).pair
    (((raw 1).vector m).pair ((raw w).vector (b+m)))))

def pins (x : Row b n m) : Pins b n m :=
  let v := vertexField b n m
  let f : Token b m ≃ Fin (b+m) := finSumFinEquiv
  (fun i _ => x.1 i,fun i _ => x.2.1 i,
   fun i => concatenate (v.bits (x.2.2.1 i).1) (v.bits (x.2.2.1 i).2),
   fun i _ => x.2.2.2.1 i,
   fun i => digits (fieldWidth b n m) (x.2.2.2.2 (f.symm i)).val)

theorem parse_row (x : Row b n m) :
    (layout b n m).parse ((rowField b n m).bits x) = pins x :=
  (layout b n m).recover (pins x)

def rankBus (p : Pins b n m) (i : Token b m) : Bus (fieldWidth b n m) :=
  p.2.2.2.2 (finSumFinEquiv i)

theorem rank_value (x : Row b n m) (i : Token b m) :
    number (fieldWidth b n m) (rankBus (pins x) i) = (x.2.2.2.2 i).val := by
  have h : Fintype.card (Token b m) + 1 ≤ 2^fieldWidth b n m := by
    rw [Token,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
    exact (show b+m+1 ≤ b+n+m+1 by omega).trans (field_capacity b n m)
  simp only [rankBus,pins,Equiv.symm_apply_apply]
  exact number_digits _ _ ((x.2.2.2.2 i).isLt.trans_le h)

/-- Check both endpoint words against the same vertex constant. -/
def incident (p : Pins b n m) (i : Fin m) (v : Vertex b n) : Output Bool :=
  let w := fieldWidth b n m
  let z := p.2.2.1 i
  let y := List.ofFn ((vertexField b n m).bits v)
  let a := different (List.ofFn (front w w z)) y
  let d := different (List.ofFn (back w w z)) y
  ⟨Bool.xor (a.value && d.value) true,a.gates+d.gates+2⟩

theorem incident_gates (p : Pins b n m) (i : Fin m) (v : Vertex b n) :
    (incident p i v).gates = 4*fieldWidth b n m+2 := by
  simp only [incident,different_cost,List.length_ofFn,min_self]
  ring

theorem incident_value (x : Row b n m) (i : Fin m) (v : Vertex b n) :
    (incident (pins x) i v).value = (Summary.Bits.decode x).incidence i v := by
  have test (a d : Bool) : Bool.xor (a && d) true = true ↔ a = false ∨ d = false := by
    cases a <;> cases d <;> decide
  have eq (u : Vertex b n) :
      List.ofFn ((vertexField b n m).bits u) = List.ofFn ((vertexField b n m).bits v) ↔ u = v :=
    ⟨fun h => (vertexField b n m).inj (List.ofFn_injective h),
      fun h => congrArg (fun z => List.ofFn ((vertexField b n m).bits z)) h⟩
  obtain ⟨a,d,p,s,r⟩ := x
  apply Bool.eq_iff_iff.mpr
  simp only [incident,pins,front_concat,back_concat,test,different_spec,
    eq,Summary.Bits.decode,decide_eq_true_eq]

/-- Compare j against i with the carry comparator. Its common bias
cancels. Both endpoints of the comparison must be live. -/
def ordered (p : Pins b n m) (i j : Token b m) : Output Bool :=
  let a := fun k => p.1 k 0
  let z := wins (Nat.log 2 (max (7*b+1) (b+n+m+1))) (rankBus p j) (rankBus p i)
  ⟨live a i && (live a j && z.value),z.gates+2⟩

theorem ordered_gates (p : Pins b n m) (i j : Token b m) :
    (ordered p i j).gates = 6*fieldWidth b n m+2 := by
  simp only [ordered,wins_gates,fieldWidth]

theorem ordered_value (x : Row b n m) (i j : Token b m) :
    (ordered (pins x) i j).value = (Summary.Bits.decode x).le i j := by
  let k := Nat.log 2 (max (7*b+1) (b+n+m+1))
  have cmp : (wins k (rankBus (pins x) j) (rankBus (pins x) i)).value =
      decide (x.2.2.2.2 i ≤ x.2.2.2.2 j) := by
    apply Bool.eq_iff_iff.mpr
    have top (a b : ℤ) : a = max a b ↔ b ≤ a :=
      ⟨fun h => (le_max_right a b).trans h.ge,fun h => (max_eq_left h).symm⟩
    rw [wins_spec,decide_eq_true_eq,decide_eq_true_eq,top]
    unfold score
    have hi : number (k+1) (rankBus (pins x) i) = (x.2.2.2.2 i).val := rank_value x i
    have hj : number (k+1) (rankBus (pins x) j) = (x.2.2.2.2 j).val := rank_value x j
    rw [hi,hj]
    omega
  have eq := congrArg (fun q => live x.1 i && (live x.1 j && q)) cmp
  obtain ⟨a,d,p,s,r⟩ := x
  exact eq

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon.parse_row
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon.rank_value
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon.incident_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon.incident_value
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon.ordered_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon.ordered_value
