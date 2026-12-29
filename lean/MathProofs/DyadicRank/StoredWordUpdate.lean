import MathProofs.DyadicRank.StoredWordSample
import MathProofs.DyadicRank.FermatWords
import MathProofs.DyadicRank.WordProduct

/-! A successful pivot has a single reciprocal. The normalized
row is both the next transcript record and a shared update input. -/
noncomputable section
namespace DyadicRank.StoredWord
open Finset
variable {I : Type} {q b : ℕ} [Fact q.Prime]

def clearCell (b q x y z : ℕ) :=
  let a := Bits.times b q y b z
  let c := Fermat.minus b q x a.1
  (c.1,a.2+c.2)

theorem clearCell_spec (hq : q ≤ 2^b) (x y z : ZMod q) :
    clearCell b q x.val y.val z.val = ((x-y*z).val,Bits.macCost b) := by
  simp only [clearCell,Bits.times_spec b hq,Fermat.minus_spec b hq,Bits.macCost,Bits.productCost]

def success (b d : ℕ) :=
  2*b*Bits.productCost b + d*Bits.productCost b + d*(d*Bits.macCost b)

variable [Fintype I]

def advance (b q : ℕ) (P : Matrix I I ℕ) (v : I → ℕ) (i : I) :=
  let a := Bits.reciprocal b q (v i)
  let u := fun k => Bits.times b q (P i k) b a.1
  let c := fun x y => clearCell b q (P x y) (v x) (u y).1
  (((fun k => (u k).1),Matrix.of fun x y => (c x y).1),
    a.2 + (∑ k, (u k).2) + ∑ x, ∑ y, (c x y).2)

theorem advance_spec (hq : q ≤ 2^b) (P : Matrix I I (ZMod q)) (v : I → ZMod q)
    (i : I) (hi : v i ≠ 0) :
    let u := fun k => P i k / v i
    advance b q (Bits.words P) (digits v) i =
      ((digits u,Bits.words (StoredPivot.update P v u)),success b (Fintype.card I)) := by
  simp only [advance,digits,Bits.words_apply,Bits.reciprocal_spec b hq _ hi,
    Bits.times_spec b hq,clearCell_spec hq,sum_const,card_univ,smul_eq_mul,
    success,div_eq_mul_inv,Bits.productCost]
  rfl

end DyadicRank.StoredWord
