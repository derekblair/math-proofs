import MathProofs.DyadicRank.MomentSepDistinct

/-! Compare the actual count with n-1 on two words. The scratch
array after the second pass is ready to consume the next list. -/
noncomputable section
namespace DyadicRank.MomentSep.Marks
open Batch (bits)
open TileController (below below_spec)
variable {n : ℕ} {a : Array Bool}

def same (h x y : ℕ) :=
  let l := below h x y
  let r := below h y x
  (!(l.1 || r.1),l.2+r.2)

theorem same_eq {h x y : ℕ} (hx : x < 2^h) (hy : y < 2^h) :
    same h x y = (decide (x = y),2*h) := by
  simp only [same,below_spec _ _ _ hx hy,below_spec _ _ _ hy hx,two_mul]
  rcases lt_trichotomy x y with h | h | h
  · simp [h,h.ne]
  · simp [h]
  · simp [h,h.ne']

def row (a : Array Bool) (xs : List (Fin n)) :=
  let b := touch a xs
  let c := clearRow xs b.1
  let d := same (bits n) b.2.1 (n-1)
  (c.1,d.1,b.2.2+c.2+d.2)

def perTarget (h : ℕ) := 3*(h+2)+h

theorem row_eq (xs : List (Fin n)) (ha : Image ([] : List (Fin n)) a) :
    Image ([] : List (Fin n)) (row a xs).1 ∧
    (row a xs).2.1 = decide (xs.toFinset.card = n-1) ∧
    (row a xs).2.2 = xs.length*perTarget (bits n)+2*bits n := by
  obtain ⟨hs,hv,hc⟩ := distinct xs ha
  have he := same_eq (count_lt xs) ((Nat.sub_le n 1).trans_lt (Batch.lt_two_pow n))
  have ht := (cleared xs hs.1).2.2
  refine ⟨reuse hs,?_,?_⟩
  · simp only [row,hv,he]
  · simp only [row,hv,he,hc,ht,perTarget]
    ring

end DyadicRank.MomentSep.Marks
