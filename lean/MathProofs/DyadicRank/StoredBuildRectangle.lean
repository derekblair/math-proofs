import MathProofs.DyadicRank.StoredBuildExchange

/-! After binding the auxiliaries the rectangle returns the
weighted product of all the specified kernels on its two shores. -/
noncomputable section
namespace DyadicRank.StoredBuild
open Finset Tape Tape.Formula
open StoredJet (Site)
variable {n j p R : ℕ} {K : Type} [CommRing K]

theorem rectangle_eq (s t : Finset (Fin n)) (a : Fin j → Col n (Site n p))
    (v : Site n p → K) (hw : ∀ i, (a i).length ≤ R) :
    Block.eval v (rectangle s t R a) =
      ∑ x ∈ s, ∑ y ∈ t, v (.inl false,x) * v (.inl true,y) *
        ∏ i, Hier.entry (readCols v (a i)) x y := by
  rw [rectangle,Block.eval,body_eq]
  simp only [direct,addAll_eq,mulAll_eq,src,dst,value,ite_true,Sum.elim_inl,Sum.elim_inr,
    bank_at,part]
  rw [← vertex_sum s]
  refine sum_congr rfl fun x _ => ?_
  rw [← vertex_sum t]
  refine sum_congr rfl fun y _ => congrArg₂ (· * ·) rfl ?_
  exact prod_congr rfl fun i _ => picked v (a i) (hw i) _ _

end DyadicRank.StoredBuild
