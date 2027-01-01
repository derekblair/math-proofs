import MathProofs.HasseJump.Selection

/-! # Extending a labelling across vertices incident to no selected edge

Leave a gap between distinct active levels. Insert each inactive vertex
after the largest scaled level of an active predecessor, using its number
of predecessors to break ties. Strictness across intervals containing an
inactive vertex is the exact condition needed for this insertion.
-/

namespace HasseJump.Clique.Active
open Finset HasseTreedepth

variable {V : Type} [Fintype V] {R : V → V → Prop} [DecidableRel R] [IsStrictOrder V R]
  {S : V → V → Bool} {f : V → ℕ}

/-- Equality along an interval forces a selected path. -/
theorem along (ok : LabelOk (coversB R) S f) {x y : V} (h : R x y) :
    f x ≤ f y ∧ (f x = f y → (∃ z, S x z = true) ∧ ∃ z, S z y = true) := by
  have single (a b : V) (e : Covers R a b) :
      f a ≤ f b ∧ (f a = f b → (∃ z, S a z = true) ∧ ∃ z, S z b = true) := by
    have step := ok a b ((coversB_eq_true R).mpr e)
    by_cases hit : S a b = true
    · exact ⟨(step.1 hit).le,fun _ => ⟨⟨_,hit⟩,⟨_,hit⟩⟩⟩
    · have lt := step.2 (Bool.eq_false_iff.mpr hit)
      exact ⟨lt.le,fun eq => (lt.ne eq).elim⟩
  have path := transGen_covers h
  clear h
  induction path using Relation.TransGen.trans_induction_on with
  | single e => exact single _ _ e
  | trans _ _ l r =>
    refine ⟨l.1.trans r.1,fun eq => ?_⟩
    exact ⟨(l.2 (le_antisymm l.1 (r.1.trans eq.ge))).1,
      (r.2 (le_antisymm r.1 (eq.ge.trans l.1))).2⟩

/-- Only active pairs need a labelling. Inactive comparabilities are
handled by a strictly monotone rank within the gap. -/
theorem spacing (A : V → Prop) (f : V → ℕ)
    (endpoints : ∀ x y, S x y = true → A x ∧ A y)
    (onCover : ∀ x y, A x → A y → Covers R x y →
      (S x y = true → f x = f y) ∧ (S x y = false → f x < f y))
    (gap : ∀ x y z, A x → A y → ¬ A z → R x z → R z y → f x < f y) :
    ∃ g, LabelOk (coversB R) S g := by
  classical
  let n := Fintype.card V + 2
  let top := fun x => (f x+1)*n
  let lower := fun z => univ.filter fun x => A x ∧ R x z
  let base := fun z => (lower z).sup top
  let pred := fun z => univ.filter fun x => R x z
  let height := fun z => (pred z).card + 1
  have small (z) : height z < n := Nat.succ_lt_succ (Nat.lt_succ_of_le (card_le_univ _))
  have up (x y) (xy : R x y) : height x < height y := by
    have sub : pred x ⊆ pred y := fun z hz =>
      mem_filter.mpr ⟨mem_univ z,trans_of R (mem_filter.mp hz).2 xy⟩
    have strict : pred x ⊂ pred y := ⟨sub,fun h => irrefl_of R x
      (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ x,xy⟩))).2⟩
    exact Nat.succ_lt_succ (card_lt_card strict)
  have weak (x y) (xy : R x y) : base x ≤ base y := by
    refine Finset.sup_le fun a ha => Finset.le_sup (f := top) ?_
    obtain ⟨_,act,lt⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_univ a,act,trans_of R lt xy⟩
  refine ⟨fun z => if A z then top z else base z + height z,?_⟩
  intro x y e
  have cov := (coversB_eq_true R).mp e
  constructor
  · intro hit
    obtain ⟨ax,ay⟩ := endpoints x y hit
    simp only [ite_eq_left ax,ite_eq_left ay,top,(onCover x y ax ay cov).1 hit]
  intro miss
  by_cases ax : A x
  · simp only [ite_eq_left ax]
    by_cases ay : A y
    · rw [ite_eq_left ay]
      exact Nat.mul_lt_mul_of_pos_right
        (Nat.succ_lt_succ ((onCover x y ax ay cov).2 miss)) (Nat.succ_pos _)
    · rw [ite_eq_right ay]
      have before : top x ≤ base y :=
        Finset.le_sup (f := top) (mem_filter.mpr ⟨mem_univ x,ax,cov.1⟩)
      unfold height
      omega
  · simp only [ite_eq_right ax]
    by_cases ay : A y
    · rw [ite_eq_left ay]
      have cap : base x ≤ f y * n := by
        refine Finset.sup_le fun a ha => ?_
        obtain ⟨_,act,lt⟩ := mem_filter.mp ha
        exact Nat.mul_le_mul_right n (gap a y x act ay ax lt cov.1)
      change base x + height x < (f y+1)*n
      rw [Nat.succ_mul]
      have := small x
      omega
    · rw [ite_eq_right ay]
      have := weak x y cov.1
      have := up x y cov.1
      omega

end HasseJump.Clique.Active
