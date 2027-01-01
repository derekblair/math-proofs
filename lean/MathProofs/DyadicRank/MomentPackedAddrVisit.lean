import MathProofs.DyadicRank.MomentPackedAddrTrail

/-! A join reads two sizes and two heads, follows the losing list
and closes both records. Include the earlier size comparison reads. -/
noncomputable section
namespace DyadicRank.MomentPacked.Cursor
open Arena (narrow)
open Batch (bits)
open MomentLink (pointer)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n A k : ℕ}

def mergeLists (A k : ℕ) (i j : Fin n) (a : Bank) :=
  bind (readAt A (sizes k n) (bits n) i a) fun x =>
  bind (readAt A (sizes k n) (bits n) j a) fun y =>
  bind (readAt A (heads k n) (bits n) i a) fun p =>
  bind (readAt A (heads k n) (bits n) j a) fun q =>
  bind (walk A k (pointer n q) j x.val (pointer n p) a) fun z =>
    close A k i j (pointer n p) (narrow (bits n) (Bits.adc (bits n) x.val y.val 0).1) z

theorem merge_bill (hk : stop k n < 2^A) (i j : Fin n) (a : Bank) :
    Bill A (mergeLists A k i j a) (splice k i j a).1 (splice k i j a).2.1 := by
  have hh := (bounds hk).2.1
  have hs : sizes k n+n*bits n < 2^A := hk
  let s := see k n a
  let z := follow k (s.head j) j (s.size i).val (s.head i) a
  let h := bits n
  refine Bill.cost (c := h+(h+(h+(h+(z.2+4*h))))) ?_ ?_
  · unfold mergeLists
    apply Bill.next (read_bill hs le_rfl _ _)
    apply Bill.next (read_bill hs le_rfl _ _)
    apply Bill.next (read_bill hh le_rfl _ _)
    apply Bill.next (read_bill hh le_rfl _ _)
    apply Bill.next (walk_bill hk (s.head j) j (s.size i).val (s.head i) a)
    exact close_bill hk i j (s.head i) _ _
  · change _ = 8*h+z.2
    ring

def chooseMerge (k : ℕ) (a : Bank) (i j : Fin n) : Bank × ℕ :=
  if i = j then (a,0) else
    let s := see k n a
    let b := (TileController.below (bits n) (s.size j).val (s.size i).val).1
    let v := if b then splice k j i a else splice k i j a
    (v.1,2*bits n+v.2.1)

def compareSizes (A k : ℕ) (a : Bank) (i j : Fin n) : Meter Bank :=
  if i = j then (a,0,0) else
    bind (readAt A (sizes k n) (bits n) j a) fun r =>
    bind (readAt A (sizes k n) (bits n) i a) fun t =>
      if (TileController.below (bits n) r.val t.val).1 then mergeLists A k j i a
      else mergeLists A k i j a

theorem compare_bill (hk : stop k n < 2^A) (a : Bank) (i j : Fin n) :
    Bill A (compareSizes A k a i j) (chooseMerge k a i j).1 (chooseMerge k a i j).2 := by
  have hs : sizes k n+n*bits n < 2^A := hk
  rw [compareSizes,chooseMerge]
  by_cases he : i = j
  · simp only [ite_eq_left he]
    exact free A a
  · simp only [ite_eq_right he,two_mul,Nat.add_assoc]
    apply Bill.next (read_bill hs le_rfl j a)
    apply Bill.next (read_bill hs le_rfl i a)
    let s := see k n a
    let b := (TileController.below (bits n) (s.size j).val (s.size i).val).1
    let v := if b then splice k j i a else splice k i j a
    change Bill A (if b then mergeLists A k j i a else mergeLists A k i j a) v.1 v.2.1
    unfold v
    split <;> exact merge_bill hk _ _ a

def arc (A k : ℕ) (a : Bank) (x y : Fin n) :=
  bind (readAt A k (bits n) x a) fun u =>
  bind (readAt A k (bits n) y a) fun v =>
    compareSizes A k a ((pointer n u).getD x) ((pointer n v).getD y)

theorem arc_bill (hk : stop k n < 2^A) (a : Bank) (x y : Fin n) :
    Bill A (arc A k a x y) (visit k a x y).1 (visit k a x y).2.1 := by
  have ht := (bounds hk).1
  let s := see k n a
  have t := compare_bill hk a (s.tag x) (s.tag y)
  have r : Bill A (arc A k a x y) (chooseMerge k a (s.tag x) (s.tag y)).1
      (bits n+(bits n+(chooseMerge k a (s.tag x) (s.tag y)).2)) := by
    unfold arc
    apply Bill.next (read_bill ht le_rfl x a)
    apply Bill.next (read_bill ht le_rfl y a)
    exact t
  dsimp only [s,chooseMerge] at r
  dsimp only [visit]
  by_cases he : (see k n a).tag x = (see k n a).tag y
  · simp only [ite_eq_left he] at r ⊢
    exact r.cost (by ring)
  · simp only [ite_eq_right he] at r ⊢
    exact r.cost (by ring)

end DyadicRank.MomentPacked.Cursor
