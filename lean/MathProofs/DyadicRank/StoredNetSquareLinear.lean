import MathProofs.DyadicRank.StoredBuildBodySize
import MathProofs.DyadicRank.StoredFastSquareFee

/-! A mixture reads a fixed list of registers. The coefficient words
are expanded into formulas using only zero and one. -/
noncomputable section
namespace DyadicRank.StoredNet
open Tape (Formula)
open Tape.Formula (value)
open StoredBuild (addAll addAll_eq addAll_small Small digit_size leaf_small)
variable {I A : Type} {k b q : ℕ}

def mixture (b : ℕ) (e : A ≃ Fin k) (c : A → ZMod q) (f : A → I) : Formula I :=
  addAll fun j => .node true (StoredDigit.numeral b (c (e.symm j)).val) (.leaf (f (e.symm j)))

theorem mixture_size (b : ℕ) (e : A ≃ Fin k) (c : A → ZMod q) (f : A → I) :
    Small (1+k*(6*b+5)) (mixture b e c f) := by
  unfold mixture
  refine addAll_small (d := 6*b+1+2+1) _ fun _ => ?_
  exact Small.times (d := 6*b+1) ⟨StoredDigit.simple _ _,digit_size _ _⟩ (leaf_small _)

theorem mixture_bound {d : ℕ} (hd : 1+k*(6*b+5) ≤ d)
    (e : A ≃ Fin k) (c : A → ZMod q) (f : A → I) :
    Small d (mixture b e c f) := by
  obtain ⟨hs,hl⟩ := mixture_size b e c f
  exact ⟨hs,hl.trans hd⟩

abbrev Coeff (q : ℕ) := DualNumber (ZMod q)

theorem mixture_eq [Fintype A] [Fact q.Prime] (hq : q ≤ 2^b)
    (e : A ≃ Fin k) (c : A → ZMod q) (f : A → I) (v : I → Coeff q) :
    value v (mixture b e c f) = ∑ i, algebraMap (ZMod q) (Coeff q) (c i) * v (f i) := by
  have he (z : ZMod q) :
      value v (StoredDigit.numeral b z.val) = algebraMap (ZMod q) (Coeff q) z := by
    rw [StoredDigit.numeral_eq v (z.val_lt.trans_le hq),
      ← map_natCast (algebraMap (ZMod q) (Coeff q)),ZMod.natCast_zmod_val]
  rw [mixture,addAll_eq]
  simp only [value,ite_true,he]
  exact e.symm.sum_comp (fun i => algebraMap (ZMod q) (Coeff q) (c i) * v (f i))

end DyadicRank.StoredNet
