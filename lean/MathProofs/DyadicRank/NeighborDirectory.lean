import MathProofs.DyadicRank.NeighborInput

/-! Each directory cell stores the two absolute endpoints of a row.
Previously written intervals remain readable when the next row is
appended. The stamp array and the raw buffer are absent from the view. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Neighbor
open Arena (Word narrow)
open Cache.Slots.Deferred (Segment)
open Packed (headWidth)
open Route (Input)
variable {n : ℕ}

abbrev Span (n : ℕ) := Word (headWidth n) × Word (headWidth n)
abbrev Directory (n : ℕ) := Array (Span n)

def bounds (a : Directory n) (x : Fin n) : Span n :=
  a[x.val]?.getD (narrow _ 0,narrow _ 0)

theorem bounds_set {a : Directory n} (ha : a.size = n) (x y : Fin n) (v : Span n) :
    bounds (a.setIfInBounds x.val v) y = if y = x then v else bounds a y := by
  have hx : x.val < a.size := by rw [ha]; exact x.isLt
  by_cases h : y = x
  · subst y
    simp [bounds,Array.getElem?_setIfInBounds,hx]
  · have ne : y.val ≠ x.val := fun e => h (Fin.ext e)
    simp [bounds,Array.getElem?_setIfInBounds,hx,h,ne,Ne.symm ne]

structure Index (n : ℕ) where
  dir : Directory n
  data : Array (Fin n)

structure Stores (a : Array (Fin n)) (v : Span n) (ys : List (Fin n)) : Prop where
  segment : Segment (headWidth n) a v.1.val ys
  stop : v.2.val = v.1.val + ys.length
  live : v.2.val ≤ a.size

def Ready (N : Input n) (a : Index n) (x : Fin n) :=
  Stores a.data (bounds a.dir x) (keep (N x)).reverse

private theorem as_list (a : Array (Fin n)) (i : ℕ) : a[i]? = a.toList[i]? := by simp

theorem Stores.extend {a b : Array (Fin n)} {v : Span n} {ys zs : List (Fin n)}
    (h : Stores a v ys) (he : b.toList = a.toList ++ zs) : Stores b v ys := by
  have hl : b.size = a.size+zs.length := by simpa using congrArg List.length he
  refine ⟨⟨h.segment.1,?_⟩,h.stop,h.live.trans (by omega)⟩
  intro i hi
  have hx : v.1.val+i < a.toList.length := by
    rw [show a.toList.length = a.size by simp]
    exact (Nat.add_lt_add_left hi _).trans_le (h.stop.symm.trans_le h.live)
  rw [as_list b,he,List.getElem?_append_left hx,← as_list a,h.segment.2 i hi]

theorem Written.size_data {x : Fin n} {ys : List (Fin n)} {a b : Buffer n}
    (h : Written x ys a b) : b.data.size = a.data.size+(keep ys).length := by
  simpa using congrArg List.length h.order

theorem Written.stores {x : Fin n} {ys : List (Fin n)} {a b : Buffer n}
    (h : Written x ys a b) (hp : a.pos.val = a.data.size) :
    Stores b.data (a.pos,b.pos) (keep ys).reverse := by
  have he : b.pos.val = a.pos.val+(keep ys).reverse.length := by
    rw [List.length_reverse,h.endPos]
  refine ⟨⟨he.symm.trans_lt b.pos.isLt,?_⟩,he,?_⟩
  · intro i _
    change b.data[a.pos.val+i]? = _
    rw [as_list b.data,h.order,hp,← show a.data.toList.length = a.data.size by simp,
      List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left]
  · exact (h.endPos.trans (by rw [hp,h.size_data])).le

end DyadicRank.Sieve.Pinned.Discovery.Neighbor
