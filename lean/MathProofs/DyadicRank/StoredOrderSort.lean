import MathProofs.DyadicRank.StoredOrderSortPair

/-! Stable packed merge sort with bounded recursion depth. Every call
borrows the beginning of the same spare buffer. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Sort
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open Lookup (Packed)

variable {w src tmp k : ℕ} {z : Bank} {xs ys : List ℕ}

theorem join_spec (hu : Sorted w tmp k src xs z)
    (hv : Sorted w tmp k (src+w*xs.length) ys (divide w tmp k src xs.length z).1)
    (hd : src+w*(xs.length+ys.length) ≤ tmp) (hr : tmp+w*(xs.length+ys.length) ≤ z.size) :
    let a := xs.length
    let b := ys.length
    let u := divide w tmp k src a z
    let v := divide w tmp k (src+w*a) b u.1
    let r := pair w src tmp a b v.1
    Band src (src+w*(a+b)) tmp (tmp+w*(a+b)) z r.1 ∧
      Packed src w r.1 ((orderedKeys xs).merge (orderedKeys ys) (fun x y => x ≤ y)) ∧
      u.2+v.2+r.2 ≤ (k+1)*(a+b)*(6*w) := by
  obtain ⟨hx,ex,cx⟩ := hu
  obtain ⟨hy,ey,cy⟩ := hv
  have lx : (orderedKeys xs).length = xs.length := List.length_mergeSort _
  have ly : (orderedKeys ys).length = ys.length := List.length_mergeSort _
  have hx' := ex.keep hy.window (.inl (by rw [lx]))
  rw (occs := .pos [1]) [← lx] at ey
  have h := pair_spec (tmp := tmp) hx' ey (by rw [lx,ly]; exact hd)
    (by rw [lx,ly,hy.window.size,hx.window.size]; exact hr)
  rw [lx,ly] at h
  obtain ⟨hb,he,hc⟩ := h
  refine ⟨?_,he,(Nat.add_le_add (Nat.add_le_add cx cy) hc).trans_eq (by ring)⟩
  refine Band.trans ?_ hb
  rw [Nat.mul_add]
  exact (hx.widen le_rfl (by omega) le_rfl (by omega)).trans
    (hy.widen (by omega) (by omega) le_rfl (by omega))

set_option maxHeartbeats 800000 in
theorem divide_spec (hp : Packed src w z xs) (hd : src+w*xs.length ≤ tmp)
    (hr : tmp+w*xs.length ≤ z.size) (hk : xs.length ≤ 2^k) :
    Sorted w tmp k src xs z := by
  induction k generalizing xs src z with
  | zero => exact small hp (by simpa using hk) _
  | succ k ih =>
    by_cases hs : xs.length ≤ 1
    · exact small hp hs _
    let l := xs.take (half xs.length)
    let r := xs.drop (half xs.length)
    obtain ⟨hl,hr',h₁,h₂,he,hm⟩ := split hk
    have ha : l ++ r = xs := List.take_append_drop ..
    obtain ⟨hx,hy⟩ := Emit.packed_append.mp (ha.symm ▸ hp : Packed src w z (l ++ r))
    have hz : w*l.length + w*r.length = w*xs.length := by rw [← Nat.mul_add,he]
    have hu := ih hx (by omega) (by omega) h₁
    have hv := ih (hu.1.gap hy le_rfl (by omega)) (by omega)
      (by rw [hu.1.window.size]; omega) h₂
    have h := join_spec hu hv (by rw [he]; exact hd) (by rw [he]; exact hr)
    dsimp only at h
    rw [he,hl,hr'] at h
    unfold Sorted
    simp only [divide,hs,ite_false,hm]
    exact h

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Sort
