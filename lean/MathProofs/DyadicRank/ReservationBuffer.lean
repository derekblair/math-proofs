import MathProofs.DyadicRank.ReservationGuard

/-! The unreserved tail is a frame. A store consumes its first
cell and cannot change any of the remaining words. The compact
array below is a witness, never a second destination. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Reservation
open Arena (narrow narrow_ok)
open Cache.Slots.Deferred (Segment)
open Scratch (Buffer reset put Tracks)
variable {α : Type} {D : ℕ} {a : Array α} {w : Buffer α D} {xs : List α}

structure Prefix (a : Array α) (w : Buffer α D) (xs : List α) : Prop where
  size : w.data.size = a.size
  cursor : w.pos.val = xs.length
  live : ∃ u : Array α, Tracks w u (narrow D a.size) ∧ u.toList = xs
  tail : ∀ i, xs.length ≤ i → w.data[i]? = a[i]?

theorem reset_prefix (hf : a.size < 2^D) : Prefix a (reset D a) [] :=
  ⟨rfl,narrow_ok _ 0 (by positivity),
    ⟨#[],Scratch.reset_tracks (narrow_ok _ _ hf).symm,rfl⟩,fun _ _ => rfl⟩

theorem Prefix.segment (h : Prefix a w xs) : Segment D w.data 0 xs := by
  obtain ⟨u,hu,rfl⟩ := h.live
  exact hu.segment

theorem Prefix.store (h : Prefix a w xs) (hf : a.size < 2^D) (x : α)
    (hc : xs.length+1 ≤ a.size) : Prefix a (put w x) (xs ++ [x]) := by
  obtain ⟨u,hu,he⟩ := h.live
  have hs : u.size = xs.length := hu.cursor.symm.trans h.cursor
  have hv := hu.put x (by rw [Array.size_push,hs,narrow_ok _ _ hf]; exact hc)
  refine ⟨hv.size.trans (narrow_ok _ _ hf),hv.cursor.trans ?_,⟨u.push x,hv,by simp [he]⟩,?_⟩
  · rw [Array.size_push,hs,List.length_append,List.length_cons,List.length_nil]
  · intro i hi
    rw [List.length_append,List.length_cons,List.length_nil] at hi
    change (w.data.setIfInBounds w.pos.val x)[i]? = _
    rw [Array.getElem?_setIfInBounds,h.cursor]
    have hr := h.tail i (by omega)
    split_ifs <;> first | exact hr | omega

theorem Prefix.append (h : Prefix a w xs) (hf : a.size < 2^D) (ys : List α)
    (hc : xs.length+ys.length ≤ a.size) :
    Prefix a (ys.foldl put w) (xs ++ ys) := by
  induction ys generalizing w xs with
  | nil => rw [List.foldl_nil,List.append_nil]; exact h
  | cons y ys ih =>
    rw [List.length_cons] at hc
    have ht := ih (w := put w y) (xs := xs ++ [y]) (h.store hf y (by omega))
      (by rw [List.length_append,List.length_cons,List.length_nil]; omega)
    simpa only [List.foldl_cons,List.append_assoc,List.cons_append,List.nil_append] using ht

end DyadicRank.Sieve.Pinned.Discovery.Reservation
