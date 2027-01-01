import MathProofs.DyadicRank.StoredWordUpdate

/-! Reconstruct one target row against the final basis. The dot
product reads only the transcript column, even for a wide panel. -/
noncomputable section
namespace DyadicRank.StoredWord
open Finset
open Bits (macCost)
variable {I J : Type} {q b : ℕ} [Fact q.Prime]

def accumulate (b q x y z : ℕ) :=
  let t := Bits.times b q y b z
  let a := Bits.plus b q x t.1
  (a.1,t.2+a.2)

theorem accumulate_spec (hq : q ≤ 2^b) (x y z : ZMod q) :
    accumulate b q x.val y.val z.val = ((x+y*z).val,macCost b) := by
  simp only [accumulate,Bits.times_spec b hq,Bits.plus_spec b hq,macCost,Bits.productCost]

variable [Fintype I]

def dot (b q : ℕ) (A : Matrix I J ℕ) (c : I → ℕ) (j : J) :=
  Bits.dotAdd b q 0 c (fun i => A i j) univ.toList

theorem dot_spec (hq : q ≤ 2^b) (A : Matrix I J (ZMod q)) (c : I → ZMod q) (j : J) :
    dot b q (Bits.words A) (digits c) j =
      ((StoredPivot.value A c j).val,Fintype.card I * macCost b) := by
  have h := Bits.dotAdd_spec b hq 0 c (fun i => A i j) univ.toList
  rw [ZMod.val_zero,add_zero,sum_map_toList,length_toList,card_univ] at h
  exact h

def correction (b d : ℕ) := d*macCost b + WordSieve.addCost b + d*macCost b

def correct (b q : ℕ) (A : Matrix I J ℕ) (v : J → ℕ) (c : I → ℕ) (j : J) (u : I → ℕ) :=
  let e := dot b q A c j
  let t := Fermat.minus b q (v j) e.1
  let a := fun i => accumulate b q (c i) t.1 (u i)
  (fun i => (a i).1,e.2+t.2+∑ i, (a i).2)

theorem correct_spec (hq : q ≤ 2^b) (A : Matrix I J (ZMod q)) (v : J → ZMod q)
    (c : I → ZMod q) (j : J) (u : I → ZMod q) :
    correct b q (Bits.words A) (digits v) (digits c) j (digits u) =
      (digits (StoredPivot.correct A v c j u),correction b (Fintype.card I)) := by
  dsimp only [correct]
  rw [dot_spec hq]
  simp only [digits,Fermat.minus_spec b hq,accumulate_spec hq,sum_const,card_univ,
    smul_eq_mul,StoredPivot.correct,correction,WordSieve.addCost]
  rfl

end DyadicRank.StoredWord
