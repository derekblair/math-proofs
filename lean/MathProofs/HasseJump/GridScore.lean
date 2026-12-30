import MathProofs.HasseJump.GridScoreBuild

/-! # Hitting the block quota

The proof uses the positive part of a feasible selection, so zero-cost
cross arcs do not change the threshold. The saturation argument later
excludes even free pairs at full score.
-/

namespace HasseJump.Clique.Grid
open HasseTreedepth SignedDecisions

variable {V B X : Type} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
  (b : V → B) (v : V → X) (up : V → Bool) (F : B → B → Prop)
  (R : V → V → Prop) [DecidableRel R] [IsStrictOrder V R]
  (w : V × V → ℤ) (good : B → X → X → Prop)
  (h : Wiring b v up F R) (hw : Rewards b v up w good)
  (onto : ∀ i x d, ∃ a, b a = i ∧ v a = x ∧ up a = d)
  (rank : ∃ f : B → ℕ, ∀ i j, F i j → f i < f j)

include h hw onto rank

theorem quota_iff :
    (∃ S, Feasible (coversB R) S ∧ (Fintype.card B : ℤ) ≤ score w S) ↔
      ∃ l r : B → X, (∀ i, good i (l i) (r i)) ∧ ∀ i j, F i j → l j = r i := by
  constructor
  · rintro ⟨S,ok,full⟩
    obtain ⟨l,r,valid,_⟩ := decode_quota h hw rank ok full
    exact ⟨l,r,valid⟩
  · rintro ⟨l,r,valid⟩
    obtain ⟨S,ok,eq,_⟩ := encode_quota h hw onto rank (l := l) (r := r) valid
    exact ⟨S,ok,eq.ge⟩

theorem optimum_iff :
    maxSel (clip w) (coversB R) = Fintype.card B ↔ ∃ l r, Compatible F good l r := by
  rw [← quota_iff b v up F R w good h hw onto rank]
  obtain ⟨S,ok,eq,best⟩ := clipped_optimum w R
  constructor
  · intro full
    exact ⟨S,ok,by rw [eq,full]⟩
  · rintro ⟨T,legal,full⟩
    have upper := score_bound h hw ok
    have lower := full.trans (best T legal)
    omega

theorem winner_quota (S : Selection V) (win : S ∈ winners w R) :
    score w S = (Fintype.card B : ℤ) ↔ ∃ l r, Compatible F good l r := by
  classical
  rw [winners,Finset.mem_filter] at win
  rw [win.2.2,← optimum_iff b v up F R w good h hw onto rank]
  omega

end HasseJump.Clique.Grid
