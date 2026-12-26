import MathProofs.HasseJump.RankIntegral

/-! # Conditioning a disjoint union on a third, visible order

The bridge C can vary with the two fixed child orders. Its intersections
with the children are exactly their respective sets of visible vertices.
-/
namespace HasseJump.Extrema
open Finset Sheets SignedBags URMTreewidth
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {A B C : Finset V}

theorem bridge (sep : Disjoint A B) (sub : C ⊆ A ∪ B)
    (a : WeakOrder A) (b : WeakOrder B) (c : WeakOrder C)
    (l : Same (A ∩ C) (rank a) (rank c)) (r : Same (B ∩ C) (rank b) (rank c)) :
    (∑ w : WeakOrder ↥(A ∪ B),
      if (Same A (rank w) (rank a) ∧ Same B (rank w) (rank b)) ∧ Same C (rank w) (rank c)
      then charge w else 0) =
    charge a * charge b * (polarity ((A ∩ C).image (rank a)).card *
      polarity ((B ∩ C).image (rank b)).card * charge c) := by
  have cover : A ∪ (B ∪ C) = A ∪ B := by rw [← union_assoc,union_eq_left.mpr sub]
  have meet : A ∩ (B ∪ C) = A ∩ C := by
    rw [inter_union_distrib_left,disjoint_iff_inter_eq_empty.mp sep,empty_union]
  rw [splitSum (fun w : WeakOrder ↥(A ∪ B) => compress (B ∪ C) (rank w))]
  have re := pair_charge (D := B ∪ C) rfl b c r
  calc
    _ = charge a * polarity ((A ∩ C).image (rank a)).card *
        (∑ v : WeakOrder ↥(B ∪ C),
          if Same B (rank v) (rank b) ∧ Same C (rank v) (rank c) then charge v else 0) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro v _
      by_cases ok : Same B (rank v) (rank b) ∧ Same C (rank v) (rank c)
      · have u : Same (A ∩ (B ∪ C)) (rank a) (rank v) := by
          rw [meet]
          exact l.trans (ok.2.symm.sub inter_subset_right)
        have h := pair_charge cover a v u
        rw [meet,mul_right_comm] at h
        rw [ite_eq_left ok,← h]
        apply sum_congr rfl
        intro w _
        by_cases t : Same (B ∪ C) (rank w) (rank v)
        · have i := (t.sub subset_union_left).trans ok.1
          have j := (t.sub subset_union_right).trans ok.2
          simp [compress_eq,t,i,j]
        · simp [compress_eq,t]
      · rw [ite_eq_right ok,mul_zero]
        apply sum_eq_zero
        intro w _
        by_cases t : Same (B ∪ C) (rank w) (rank v)
        · have bad : ¬ ((Same A (rank w) (rank a) ∧ Same B (rank w) (rank b)) ∧
              Same C (rank w) (rank c)) := fun h =>
            ok ⟨(t.symm.sub subset_union_left).trans h.1.2,
              (t.symm.sub subset_union_right).trans h.2⟩
          simp [bad]
        · simp [compress_eq,t]
    _ = _ := by rw [re]; ring

variable {I : Type} [DecidableEq I] {X Y : Finset I}

omit [DecidableEq I] in
theorem same_image (p : I → V) (X : Finset I) (f g : V → ℕ) :
    Same (X.image p) f g ↔ Same X (f ∘ p) (g ∘ p) := by
  constructor
  · exact fun h i hi j hj => h _ (mem_image_of_mem p hi) _ (mem_image_of_mem p hj)
  · intro h x hx y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact h i hi j hj

omit [DecidableEq I] [DecidableEq V] in
theorem descend (p : I → V) (z : I → ℕ)
    (eq : ∀ i ∈ X, ∀ j ∈ X, p i = p j → z i = z j) :
    ∃ f : V → ℕ, ∀ i ∈ X, f (p i) = z i := by
  let P := fun x => ∃ i ∈ X, p i = x
  refine ⟨fun x => if h : P x then z (Classical.choose h) else 0,?_⟩
  intro i hi
  have h : P (p i) := ⟨i,hi,rfl⟩
  dsimp only
  rw [dite_eq_left h]
  exact eq _ (Classical.choose_spec h).1 i hi (Classical.choose_spec h).2

/-- Several tokens may name the same vertex. Child agreement forces
these tokens to tie. No multiplicity for equal or repeated pins. -/
theorem named_bridge (sep : Disjoint A B) (p : I → V)
    (sx : X.image p ⊆ A) (sy : Y.image p ⊆ B)
    (a : WeakOrder A) (b : WeakOrder B) (z : WeakOrder ↥(X ∪ Y))
    (l : Same X (rank a ∘ p) (rank z)) (r : Same Y (rank b ∘ p) (rank z)) :
    (∑ w : WeakOrder ↥(A ∪ B),
      if (Same A (rank w) (rank a) ∧ Same B (rank w) (rank b)) ∧
        Same (X ∪ Y) (rank w ∘ p) (rank z) then charge w else 0) =
    charge a * charge b * (polarity (X.image (rank a ∘ p)).card *
      polarity (Y.image (rank b ∘ p)).card * charge z) := by
  let C := (X ∪ Y).image p
  have sub : C ⊆ A ∪ B := by unfold C; rw [image_union]; exact union_subset_union sx sy
  have left : A ∩ C = X.image p := by
    unfold C
    rw [image_union,inter_union_distrib_left,inter_eq_right.mpr sx,
      disjoint_iff_inter_eq_empty.mp (sep.mono_right sy),union_empty]
  have right : B ∩ C = Y.image p := by
    unfold C
    rw [image_union,inter_union_distrib_left,inter_eq_right.mpr sy,
      disjoint_iff_inter_eq_empty.mp (sep.symm.mono_right sx),empty_union]
  have diff (i) (hi : i ∈ X) (j) (hj : j ∈ Y) : p i ≠ p j := by
    intro e
    exact disjoint_left.mp sep (sx (mem_image_of_mem p hi)) (e.symm ▸ sy (mem_image_of_mem p hj))
  obtain ⟨f,hf⟩ := descend (X := X ∪ Y) p (rank z) (by
    intro i hi j hj e
    rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
    · exact (l.eq hi hj).mp (congrArg (rank a) e)
    · exact (diff i hi j hj e).elim
    · exact (diff j hj i hi e.symm).elim
    · exact (r.eq hi hj).mp (congrArg (rank b) e))
  let c := compress C f
  have same : Same (X ∪ Y) (rank c ∘ p) (rank z) := by
    refine ((same_image p (X ∪ Y) _ _).mp (compressed C f).symm).trans ?_
    intro i hi j hj
    simp only [Function.comp_apply,hf i hi,hf j hj]
  have lc : Same (A ∩ C) (rank a) (rank c) := by
    rw [left,same_image]
    exact l.trans (same.symm.sub subset_union_left)
  have rc : Same (B ∩ C) (rank b) (rank c) := by
    rw [right,same_image]
    exact r.trans (same.symm.sub subset_union_right)
  have cost : charge c = charge z := by
    have h := same.card
    rw [← image_image] at h
    change (C.image (rank c)).card = ((X ∪ Y).image (rank z)).card at h
    rw [image_rank,image_rank,card_range,card_range] at h
    exact congrArg polarity h
  have h := bridge sep sub a b c lc rc
  rw [left,right,image_image,image_image,cost] at h
  refine Eq.trans (sum_congr rfl fun w _ => ?_) h
  have test : Same (X ∪ Y) (rank w ∘ p) (rank z) ↔ Same C (rank w) (rank c) := by
    unfold C
    rw [same_image]
    exact ⟨fun t => t.trans same.symm,fun t => t.trans same⟩
  simp only [test]

end
end HasseJump.Extrema
