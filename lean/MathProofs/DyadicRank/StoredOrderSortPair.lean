import MathProofs.DyadicRank.StoredOrderMerge
import MathProofs.DyadicRank.StoredOrderSortWindow

/-! Each completed merge is copied back into the input interval.
Both calls read and write the same bank, with a single scratch run. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Sort
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open Lookup (Packed)

def pair (w src tmp a b : ℕ) (z : Bank) :=
  let u := combine w src (src+w*a) tmp a b z
  let v := combine w tmp tmp src (a+b) 0 u.1
  (v.1,u.2+v.2)

variable {w src tmp : ℕ} {z : Bank} {xs ys : List ℕ}

theorem pair_spec (hx : Packed src w z xs) (hy : Packed (src+w*xs.length) w z ys)
    (hd : src+w*(xs.length+ys.length) ≤ tmp) (hr : tmp+w*(xs.length+ys.length) ≤ z.size) :
    let m := xs.length + ys.length
    let v := pair w src tmp xs.length ys.length z
    Band src (src+w*m) tmp (tmp+w*m) z v.1 ∧
      Packed src w v.1 (xs.merge ys (fun x y => x ≤ y)) ∧ v.2 ≤ m*(6*w) := by
  obtain ⟨hw,hp,hc⟩ := combine_spec hx hy hr
    (.inl (by rw [Nat.mul_add] at hd; omega)) (.inl (by rw [Nat.mul_add] at hd; omega))
  have hs : src ≤ tmp := by omega
  have he : src+w*(xs.length+ys.length) ≤ tmp+w*(xs.length+ys.length) := by omega
  have hv := copy_spec hp (dst := src) (by
    rw [List.length_merge]; exact he.trans (hr.trans_eq hw.size.symm))
    (.inr (by rw [List.length_merge]; exact hd))
  simp only [List.length_merge] at hv
  exact ⟨Band.of_writes hw hv.1 hs he,hv.2.1,(Nat.add_le_add hc hv.2.2).trans_eq (by ring)⟩

def divide (w tmp : ℕ) : ℕ → ℕ → ℕ → Bank → Bank × ℕ
  | 0, _, _, z => (z,0)
  | k+1, src, m, z =>
    if m ≤ 1 then (z,0) else
      let a := half m
      let u := divide w tmp k src a z
      let v := divide w tmp k (src+w*a) (m-a) u.1
      let r := pair w src tmp a (m-a) v.1
      (r.1,u.2 + v.2 + r.2)

def Sorted (w tmp k src : ℕ) (xs : List ℕ) (z : Bank) :=
  let u := divide w tmp k src xs.length z
  Band src (src+w*xs.length) tmp (tmp+w*xs.length) z u.1 ∧
    Packed src w u.1 (orderedKeys xs) ∧ u.2 ≤ k*xs.length*(6*w)

theorem small (hx : Packed src w z xs) (hs : xs.length ≤ 1) (k : ℕ) :
    Sorted w tmp k src xs z := by
  have he : orderedKeys xs = xs := by
    cases xs with
    | nil => simp [orderedKeys]
    | cons a xs =>
      have : xs = [] := List.length_eq_zero_iff.mp (by rw [List.length_cons] at hs; omega)
      simp [this,orderedKeys]
  have hd : divide w tmp k src xs.length z = (z,0) := by
    cases k <;> simp [divide,hs]
  unfold Sorted
  rw [hd,he]
  exact ⟨Band.refl ..,hx,Nat.zero_le _⟩

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Sort
