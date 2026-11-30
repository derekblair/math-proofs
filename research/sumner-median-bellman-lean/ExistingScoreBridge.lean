import MedianBellman
import MedianFeedbackLocal

namespace SumnerMedianBellman
variable {V : Type*} [DecidableEq V]

theorem sum_map_finset (k : V → Nat) (l : List V) (nd : l.Nodup) :
    (∑ u ∈ l.toFinset, k u) = (l.map k).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, hy⟩ := List.nodup_cons.mp nd
    have ht : x ∉ xs.toFinset := by simpa using hx
    simp [List.toFinset_cons, Finset.sum_insert ht, ih hy]

def boolWeight (arc : V → V → Bool) (x y : V) : Nat := SumnerMedian.one (arc x y)

theorem forward_existing_score (arc : V → V → Bool) (l : List V) (nd : l.Nodup) :
    forward (boolWeight arc) l = SumnerMedian.score arc l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨_, hs⟩ := List.nodup_cons.mp nd
    rw [forward, ih hs, sum_map_finset (boolWeight arc x) xs hs]
    rfl

/-- A true exact Boolean check supplies the global score-optimality premise
used by the existing median-order branch-deadline embedding theorem. -/
theorem existing_score_check (arc : V → V → Bool) (l : List V) (nd : l.Nodup) :
    leadingCheck (boolWeight arc) l.toFinset l = true ↔
      ∀ u, l.Perm u → SumnerMedian.score arc u ≤ SumnerMedian.score arc l := by
  rw [check_reflect]
  unfold isOptimal
  constructor
  · intro ⟨_, h⟩ u hu
    have ho := (order_iff_perm (l := u) nd).mpr hu.symm
    simpa only [forward_existing_score arc u ho.1, forward_existing_score arc l nd] using h u ho
  · intro h
    refine ⟨⟨nd, rfl⟩, ?_⟩
    intro u hu
    have hp := (order_iff_perm (l := u) nd).mp hu
    simpa only [forward_existing_score arc u hu.1, forward_existing_score arc l nd] using h u hp.symm

/-- Checked caller-supplied table entries also discharge the original
embedding premise; their generation process need not be trusted. -/
theorem checked_table_existing_score (arc : V → V → Bool) (l : List V) (nd : l.Nodup)
    (entry : Finset V → Nat) (ok : tableCheck (boolWeight arc) l.toFinset entry = true) :
    SumnerMedian.score arc l = entry l.toFinset ↔
      ∀ u, l.Perm u → SumnerMedian.score arc u ≤ SumnerMedian.score arc l := by
  calc
    SumnerMedian.score arc l = entry l.toFinset ↔
        forward (boolWeight arc) l = entry l.toFinset := by rw [forward_existing_score arc l nd]
    _ ↔ isOptimal (boolWeight arc) l.toFinset l :=
      checked_table_order (boolWeight arc) l.toFinset entry ok (Finset.Subset.refl _) ⟨nd, rfl⟩
    _ ↔ leadingCheck (boolWeight arc) l.toFinset l = true := (check_reflect _ _ _).symm
    _ ↔ _ := existing_score_check arc l nd

#print axioms checked_table_existing_score
#print axioms existing_score_check
end SumnerMedianBellman
