import URMRows

namespace URMForestLift.Reduction.Summary.Bits
variable {T : Type} [Fintype T] [DecidableEq T]

abbrev Code (T : Type) [Fintype T] := T → Fin (Fintype.card T + 1)

/-- Each child supplies comparisons on the tokens it sees.
Both constraints apply on the overlap. -/
abbrev Fits (mask : T → Bool) (le : T → T → Bool) {R : Type} [LinearOrder R]
    (r : T → R) :=
  ∀ i j, mask i = true → mask j = true → decide (r i ≤ r j) = le i j

def refinements (a b : T → Bool) (p q : T → T → Bool) : Finset (Code T) :=
  Finset.univ.filter fun c => indexRank c = c ∧ Fits a p c ∧ Fits b q c

omit [DecidableEq T] in
theorem index_congr {R S : Type} [LinearOrder R] [LinearOrder S] (r : T → R) (s : T → S)
    (h : ∀ i j, r i ≤ r j ↔ s i ≤ s j) : indexRank r = indexRank s := by
  funext i
  apply Fin.ext
  simp only [indexRank, ← not_le, h]

omit [DecidableEq T] in
theorem index_fits (a : T → Bool) (p : T → T → Bool) (r : T → ℚ) :
    Fits a p (indexRank r) ↔ Fits a p r := by
  have e (i j : T) : decide (indexRank r i ≤ indexRank r j) = decide (r i ≤ r j) :=
    decide_eq_decide.mpr (indexRank_le r i j)
  simp only [Fits,e]

theorem complete (a b : T → Bool) (p q : T → T → Bool) (r : T → ℚ) :
    indexRank r ∈ refinements a b p q ↔ Fits a p r ∧ Fits b q r := by
  have e := index_congr (indexRank r) r (indexRank_le r)
  simp [refinements,e,index_fits]

theorem unique_cell (a b : T → Bool) (p q : T → T → Bool) (r : T → ℚ)
    (h : Fits a p r ∧ Fits b q r) :
    ∃! c ∈ refinements a b p q, ∀ i j, c i ≤ c j ↔ r i ≤ r j := by
  refine ⟨indexRank r,⟨(complete ..).mpr h,indexRank_le r⟩,?_⟩
  rintro c ⟨hc,cmp⟩
  exact (Finset.mem_filter.mp hc).2.1.symm.trans (index_congr c r cmp)

theorem realize (a b : T → Bool) (p q : T → T → Bool)
    {c : Code T} (hc : c ∈ refinements a b p q) :
    ∃ r : T → ℚ, Fits a p r ∧ Fits b q r ∧ indexRank r = c := by
  let r : T → ℚ := fun i => (c i).val
  have e : indexRank r = c := by
    refine (index_congr r c ?_).trans (Finset.mem_filter.mp hc).2.1
    intro i j
    simp only [r, Nat.cast_le, Fin.le_def]
  exact ⟨r,((complete a b p q r).mp (e.symm ▸ hc)).1,
    ((complete a b p q r).mp (e.symm ▸ hc)).2,e⟩

end URMForestLift.Reduction.Summary.Bits
#print axioms URMForestLift.Reduction.Summary.Bits.index_congr
#print axioms URMForestLift.Reduction.Summary.Bits.index_fits
#print axioms URMForestLift.Reduction.Summary.Bits.complete
#print axioms URMForestLift.Reduction.Summary.Bits.unique_cell
#print axioms URMForestLift.Reduction.Summary.Bits.realize
