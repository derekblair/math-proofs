import MathProofs.DyadicRank.DestinationBuffer
import MathProofs.DyadicRank.ForwardPeak

/-! Stream a chain into the current image block. Its start is
implicit in the last header. Only one end is committed per job. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Destination
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (advance advance_spec)
open Packed (dataWidth)
open Forward (width)
variable {n : ℕ}

structure Row (n : ℕ) where
  data : Buffer (Fin n) (dataWidth n)
  need : Word (width n)

def beginRow (w : Buffer (Fin n) (dataWidth n)) : Row n :=
  ⟨w,narrow _ 1⟩

def accept (r : Row n) (x : Fin n) : Row n :=
  ⟨put r.data x,(advance (width n) r.need.val 1).1⟩

theorem accept_spec (xs : List (Fin n)) (r : Row n) {ys : List (Fin n)}
    (h : Stores r.data ys) (hd : ys.length+xs.length < 2^dataWidth n)
    (ht : r.need.val+xs.length < 2^width n) :
    let z := xs.foldl accept r
    Stores z.data (ys ++ xs) ∧ z.need.val = r.need.val+xs.length := by
  induction xs generalizing r ys with
  | nil => exact ⟨by rw [List.append_nil]; exact h,rfl⟩
  | cons x xs ih =>
    rw [List.length_cons] at hd ht
    have ha : (accept r x).need.val = r.need.val+1 :=
      (advance_spec (L := width n) (x := r.need.val) (y := 1) (by omega)).2
    obtain ⟨hs,hv⟩ := ih (ys := ys ++ [x]) (accept r x) (h.put x (by omega))
      (by simp only [List.length_append,List.length_cons,List.length_nil]; omega) (by rw [ha]; omega)
    rw [List.foldl_cons]
    refine ⟨?_,hv.trans ?_⟩
    · simpa only [List.append_assoc,List.cons_append,List.nil_append] using hs
    · rw [ha,List.length_cons]
      omega

theorem row_spec {w : Buffer (Fin n) (dataWidth n)} {ys : List (Fin n)}
    (h : Stores w ys) (xs : List (Fin n)) (hd : ys.length+xs.length < 2^dataWidth n)
    (ht : xs.length+1 < 2^width n) :
    let z := xs.foldl accept (beginRow w)
    Stores z.data (ys ++ xs) ∧ z.need.val = xs.length+1 := by
  have he : (beginRow w).need.val = 1 := narrow_ok _ _ (by omega)
  obtain ⟨hs,hv⟩ := accept_spec xs (beginRow w) h hd (by rw [he]; omega)
  exact ⟨hs,hv.trans (by rw [he,add_comm])⟩

end DyadicRank.Sieve.Pinned.Discovery.Destination
