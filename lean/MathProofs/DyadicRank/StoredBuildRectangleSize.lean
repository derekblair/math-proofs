import MathProofs.DyadicRank.StoredBuildLimits
import MathProofs.DyadicRank.StoredBuildBodySize
import MathProofs.DyadicRank.StoredBuildBankSize
import MathProofs.DyadicRank.StoredCutLoad

/-! The selected body pays the lesser volume. A single constant
factor also covers the padding and every auxiliary copy. -/
noncomputable section
namespace DyadicRank.StoredBuild
open Finset Tape Tape.Formula Tape.Ram
open StoredCut (volume hybridCost)
open StoredJet (Site)
variable {n j p R D : ℕ} {s t : Finset (Fin n)} {c : Fin n → ℕ}

theorem body_spec (s t : Finset (Fin n)) (hj : j ≤ p) (hr : 1 ≤ R) :
    SimpleFormula (body s t p j R) ∧ (body s t p j R).size+2 ≤
      4*((s.card+t.card+1)*volume (s.card+t.card) p R*(4*p+10)) := by
  unfold body volume
  split
  next h =>
    rw [min_eq_left h]
    obtain ⟨hs,hl⟩ := expand_small s t p j R
    exact ⟨hs,(Nat.add_le_add_right hl 2).trans (tuple_limit _ _ hj hr)⟩
  next h =>
    rw [min_eq_right (le_of_not_ge h)]
    obtain ⟨hs,hl⟩ := direct_small s t p j R
    exact ⟨hs,(Nat.add_le_add_right hl 2).trans (direct_limit _ _ hj hr)⟩

theorem rectangle_spec (s t : Finset (Fin n)) (a : Fin j → Col n (Site n p))
    (hc : ∀ x, 1 ≤ c x) (ha : ∀ i, Fits c (a i)) (hj : j ≤ p) (hr : 1 ≤ R) (hd : R ≤ D) :
    (rectangle s t R a).Simple ∧ (rectangle s t R a).cost ≤ 4*hybridCost s t c p D := by
  obtain ⟨hs,hl⟩ := body_spec s t hj hr
  refine ⟨⟨bank_simple hc ha,hs⟩,?_⟩
  rw [rectangle,Block.atom_cost,hybridCost,mul_add 4]
  have hb := bank_size (s := s) (t := t) (R := R) hc ha
  have hy : 2*j*R ≤ 4*(p*D) := by
    rw [mul_assoc]
    exact Nat.mul_le_mul (by decide) (Nat.mul_le_mul hj hd)
  have hm := hb.trans (Nat.mul_le_mul_left _ hy)
  have ht := hl.trans (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (StoredCut.volume_le (p := p) (S := s.card+t.card) le_rfl hd))))
  refine le_trans ?_ ((Nat.add_le_add hm ht).trans_eq (by ring))
  exact le_of_eq (by ring)

end DyadicRank.StoredBuild
