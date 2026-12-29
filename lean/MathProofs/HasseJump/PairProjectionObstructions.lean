import MathProofs.HasseJump.PairProjectionStars

/-! # Obstructions to consistently oriented Hasse stars

The two tests use covers of the full order. No new cover is inserted
when vertices are removed.
-/

namespace HasseJump.PairProjection.Intrinsic
open HasseTreedepth Param Finset

variable (P : Poset) (A : Finset (Fin P.code.N))

def Fits : Prop :=
  ∃ D : StarDeletion (HasseAdj P.code.rel) A, ∃ side, D.Uniform side

theorem fits_iff :
    let R := surviving (Covers P.code.rel) A
    Fits P A ↔ (∀ x y z, R x y → R y z → False) ∧
      (∀ x y z w, R x y → R z y → R z w → x = z ∨ y = w) := by
  let R := surviving (Covers P.code.rel) A
  constructor
  · rintro ⟨D,side,uniform⟩
    have ends {x y} (e : R x y) :
        (side (D.center x) = true → y = D.center x) ∧
        (side (D.center x) = false → x = D.center x) := by
      obtain ⟨eq,ex|ey⟩ := D.edge x y e.1 e.2.1 (.inl e.2.2)
      · refine ⟨fun on => ?_,fun _ => ex⟩
        by_contra ne
        have leaf := uniform y e.2.1 (fun h => ne (h.trans eq.symm))
        rw [← eq,if_pos on,← ex] at leaf
        exact P.isPoset.irrefl x (P.isPoset.trans x y x e.2.2.1 leaf.1)
      · refine ⟨fun _ => ey.trans eq.symm,fun off => ?_⟩
        by_contra ne
        have leaf := uniform x e.1 ne
        rw [if_neg (Bool.eq_false_iff.mp off),eq,← ey] at leaf
        exact P.isPoset.irrefl x (P.isPoset.trans x y x e.2.2.1 leaf.1)
    have same {x y} (e : R x y) := (D.edge x y e.1 e.2.1 (.inl e.2.2)).1
    have diff {x y} (e : R x y) : x ≠ y := by
      rintro rfl
      exact P.isPoset.irrefl x e.2.2.1
    constructor
    · intro x y z xy yz
      cases h : side (D.center y) with
      | true => exact diff yz (((ends xy).1 ((congrArg side (same xy)).trans h)).trans
          ((same xy).trans ((ends yz).1 h).symm))
      | false => exact diff xy (((ends xy).2 ((congrArg side (same xy)).trans h)).trans
          ((same xy).trans ((ends yz).2 h).symm))
    · intro x y z w xy zy zw
      have e := (same xy).trans (same zy).symm
      cases h : side (D.center z) with
      | true => exact .inr (((ends xy).1 ((congrArg side e).trans h)).trans
          (e.trans ((ends zw).1 h).symm))
      | false => exact .inl (((ends xy).2 ((congrArg side e).trans h)).trans
          (e.trans ((ends zw).2 h).symm))
  · exact fun h => uniform_stars h.1 h.2

noncomputable def distance := sInf {k | ∃ A, Fits P A ∧ A.card = k}

theorem attained : ∃ A, Fits P A ∧ A.card = distance P := by
  have full : Fits P univ := by
    apply (fits_iff P univ).mpr
    exact ⟨fun x _ _ a _ => a.1 (mem_univ x),fun x _ _ _ a _ _ => (a.1 (mem_univ x)).elim⟩
  exact csInf_mem (s := {k | ∃ A, Fits P A ∧ A.card = k}) ⟨_,univ,full,rfl⟩

theorem distance_le (h : Fits P A) : distance P ≤ A.card :=
  Nat.sInf_le (s := {k | ∃ A, Fits P A ∧ A.card = k}) ⟨A,h,rfl⟩

end HasseJump.PairProjection.Intrinsic
