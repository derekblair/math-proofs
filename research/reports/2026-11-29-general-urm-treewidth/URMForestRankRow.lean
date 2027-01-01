import URMForestRankArray

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open Finset
open URMForestLift.Reduction.Output (unindex ranks row endpoints selected)
variable {v m d : ℕ} (B : Finset (Fin v)) (H : Finset (Fin m))

/-- Numbering includes all bag positions, even the inactive ones.
The compression retains the original names of its occurrences. -/
def used : Token v m → Bool :=
  Sum.elim (fun i => decide (i ∈ B)) (fun j => decide (j ∈ H))

def source : Token B.card H.card → Token v m :=
  Sum.map (B.orderEmbOfFin rfl) (H.orderEmbOfFin rfl)

theorem source_inj : Function.Injective (source B H) := by
  intro i j h
  cases i with
  | inl x =>
    cases j with
    | inl y => exact congrArg Sum.inl ((B.orderEmbOfFin rfl).injective (Sum.inl.inj h))
    | inr _ => cases h
  | inr x =>
    cases j with
    | inl _ => cases h
    | inr y => exact congrArg Sum.inr ((H.orderEmbOfFin rfl).injective (Sum.inr.inj h))

theorem used_iff (j : Token v m) :
    used B H j = true ↔ ∃ i, source B H i = j := by
  constructor
  · intro h
    cases j with
    | inl x =>
      have hx : x ∈ B := of_decide_eq_true h
      exact ⟨.inl ((B.orderIsoOfFin rfl).symm ⟨x,hx⟩),
        congrArg Sum.inl (unindex B ⟨x,hx⟩)⟩
    | inr e =>
      have he : e ∈ H := of_decide_eq_true h
      exact ⟨.inr ((H.orderIsoOfFin rfl).symm ⟨e,he⟩),
        congrArg Sum.inr (unindex H ⟨e,he⟩)⟩
  · rintro ⟨i,rfl⟩
    cases i with
    | inl x => exact decide_eq_true (B.orderEmbOfFin_mem rfl x)
    | inr e => exact decide_eq_true (H.orderEmbOfFin_mem rfl e)

variable (u : Fin v → ℕ) (w : Fin m → Weight)

def inputRanks : Token v m → ℕ := Sum.elim u (fun i => (ofLex (w i)).1)

def fields (d : ℕ) : Output (Code (Token B.card H.card)) :=
  let z := rankArray (used B H) (fun j => digits d (inputRanks u w j))
  ⟨fun i => readIndex (Fintype.card (Token B.card H.card)) (z.value (source B H i)),z.gates⟩

theorem fields_gates (d : ℕ) : (fields B H u w d).gates = rankPrice v m d :=
  rankArray_gates (used B H) (fun j => digits d (inputRanks u w j))

theorem fields_spec (hu : ∀ x, u x < 2^d) (hw : ∀ i, (ofLex (w i)).1 < 2^d)
    (room : v+m < 2^(d+1)) :
    (fields B H u w d).value = indexRank (inputRanks u w ∘ source B H) := by
  have fit (i : Token v m) : inputRanks u w i < 2^d := by
    cases i with
    | inl x => exact hu x
    | inr e => exact hw e
  funext i
  exact readIndex_spec (used B H) (inputRanks u w) (source B H)
    (source_inj B H) (used_iff B H) fit room i

variable (T : Finset (Fin v)) (t : URMForestLift.Reduction.Tree (Fin m) (Fin v))
    (cover : Fin v → Bool)

/-- Supply the rank field to the actual row. The endpoint and
occurrence routing are still the reference functions. -/
def rankedRow (d : ℕ) : Output (Row B.card (t.vertices \ B).card t.edges.card) :=
  let z := fields B t.edges u w d
  ⟨(URMForestLift.Reduction.Output.mask B T,cover ∘ B.orderEmbOfFin rfl,
    endpoints B t,selected t w,z.value),z.gates⟩

theorem rankedRow_eq (hu : ∀ x, u x < 2^d) (hw : ∀ i, (ofLex (w i)).1 < 2^d)
    (room : v+m < 2^(d+1)) :
    rankedRow B u w T t cover d = ⟨row B T t cover u w,rankPrice v m d⟩ := by
  have eq : inputRanks u w ∘ source B t.edges = ranks B t u w := by
    funext i
    cases i <;> rfl
  simp only [rankedRow,fields_spec B t.edges u w hu hw room,fields_gates,eq,row]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.source_inj
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.used_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.fields_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.fields_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.rankedRow_eq
