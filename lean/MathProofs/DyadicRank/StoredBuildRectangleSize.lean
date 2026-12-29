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
variable {n j p P R D : ℕ} {s t : Finset (Fin n)} {c : Fin n → ℕ}

theorem body_spec (p : ℕ) (s t : Finset (Fin n)) (hj : j ≤ P) (hr : 1 ≤ R) :
    SimpleFormula (body s t p j R) ∧ (body s t p j R).size+2 ≤
      4*((s.card+t.card+1)*volume (s.card+t.card) P R*(4*P+10)) := by
  have hv : volume (s.card+t.card) j R ≤ volume (s.card+t.card) P R :=
    min_le_min (Nat.pow_le_pow_right hr hj) le_rfl
  have ht := Nat.mul_le_mul_left 4 (Nat.mul_le_mul
    (Nat.mul_le_mul_left (s.card+t.card+1) hv) (show 4*j+10 ≤ 4*P+10 by omega))
  unfold body
  split
  next h =>
    rw [volume,min_eq_left h] at ht
    obtain ⟨hs,hl⟩ := expand_small s t p j R
    exact ⟨hs,(Nat.add_le_add_right hl 2).trans ((tuple_limit _ _ (le_refl j) hr).trans ht)⟩
  next h =>
    rw [volume,min_eq_right (le_of_not_ge h)] at ht
    obtain ⟨hs,hl⟩ := direct_small s t p j R
    exact ⟨hs,(Nat.add_le_add_right hl 2).trans ((direct_limit _ _ (le_refl j) hr).trans ht)⟩

theorem rectangle_spec (s t : Finset (Fin n)) (a : Fin j → Col n (Site n p))
    (hc : ∀ x, 1 ≤ c x) (ha : ∀ i, Fits c (a i)) (hj : j ≤ P) (hr : 1 ≤ R) (hd : R ≤ D) :
    (rectangle s t R a).Simple ∧ (rectangle s t R a).cost ≤ 4*hybridCost s t c P D := by
  obtain ⟨hs,hl⟩ := body_spec p s t hj hr
  refine ⟨⟨bank_simple hc ha,hs⟩,?_⟩
  rw [rectangle,Block.atom_cost,hybridCost,mul_add 4]
  have hb := bank_size (s := s) (t := t) (R := R) hc ha
  have hy : 2*j*R ≤ 4*(P*D) := by
    rw [mul_assoc]
    exact Nat.mul_le_mul (by decide) (Nat.mul_le_mul hj hd)
  have hm := hb.trans (Nat.mul_le_mul_left _ hy)
  have ht := hl.trans (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (StoredCut.volume_le (p := P) (S := s.card+t.card) le_rfl hd))))
  refine le_trans ?_ ((Nat.add_le_add hm ht).trans_eq (by ring))
  exact le_of_eq (by ring)

end DyadicRank.StoredBuild
