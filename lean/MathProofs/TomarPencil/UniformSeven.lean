import MathProofs.TomarPencil.SevenAnchors

/-! The seven-vertex test may be run with any choice of the other
column. Failure for one choice rules out the entire clique. -/
namespace TomarPencil
open Finset
variable {P L : Type*} [DecidableEq P] [DecidableEq L]

def UniformSeven (P L : Type*) [DecidableEq P] [DecidableEq L] : Prop :=
  ∀ T : TD P L, ∀ S : T.Skeleton, S.Regular → ∀ U D,
    T.Pieces S.extra U D → T.Squares S.extra U D → ∀ o ∈ S.axisPts,
      (∀ Y ∈ D, ∀ V ∈ S.cols, S.Straight Y V o) →
      (∀ Q : S.Selection U D o, Q.Matching ∧ Q.Aligned) →
      ExactCover.Divisible S.pool S.targets → ∀ F, S.Packing U D o F →
      ExactCover.Divisible S.pool (S.targets \ S.used F) →
      ∀ t ∈ S.bundle U o, (∀ Y ∈ D, S.weight Y t = 3) → S.Vertex t F →
        S.Hall o → S.Five o → ∃ V ∈ S.cols, V ≠ U ∧ ¬ S.Seven V U o t F

theorem uniform_iff_seven : UniformCases P L ↔ UniformSeven P L := by
  constructor
  · intro h T S reg U D p s o a lines test div F pack d t g w v hall five
    have u : U ∈ S.cols := mem_erase.mpr ⟨p.ne,p.common⟩
    obtain ⟨V,i⟩ := card_pos.mp (show 0 < (S.cols.erase U).card by
      rw [card_erase_of_mem u,S.cols_card]; decide)
    obtain ⟨n,j⟩ := mem_erase.mp i
    exact ⟨V,j,n,fun c => h T S reg U D p s o a lines test div F pack d t g w v hall five
      (c.clique a j u n g)⟩
  intro h T S reg U D p s o a lines test div F pack d t g w v hall five c
  obtain ⟨V,j,_,none⟩ := h T S reg U D p s o a lines test div F pack d t g w v hall five
  exact none (c.seven a j (mem_erase.mpr ⟨p.ne,p.common⟩) g)

end TomarPencil
