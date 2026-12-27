import MathProofs.DyadicRank.ReservationBuffer

/-! Reuse the prefix invariant at any valid starting cursor. The
old prefix is a proof witness only. Starting a writer needs no copy
and performs no reads from the occupied part of either bank. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Pool
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (Segment segments)
open Reservation (Prefix)
open Scratch (Buffer)
variable {α : Type} {D : ℕ} {a : Array α} {i : Word D}

theorem open_prefix (hf : a.size < 2^D) (hi : i.val ≤ a.size) :
    ∃ xs : List α, Prefix a (⟨a,i⟩ : Buffer α D) xs := by
  let xs := a.toList.take i.val
  have he : xs.length = i.val := by simp [xs,min_eq_left hi]
  have hu : xs.toArray.size = i.val := by simp [he]
  refine ⟨xs,rfl,he.symm,⟨xs.toArray,⟨(narrow_ok _ _ hf).symm,hu.symm,?_,?_⟩,by simp⟩,
    fun _ _ => rfl⟩
  · rw [hu,narrow_ok _ _ hf]
    exact hi
  · intro j hj
    rw [hu] at hj
    change a[j]? = xs.toArray[j]?
    have ht : (a.toList.take i.val)[j]? = a.toList[j]? := List.getElem?_take_of_lt hj
    simpa [xs] using ht.symm

structure Window (a b : Array α) (i : Word D) (ys : List α) : Prop where
  size : b.size = a.size
  below : ∀ j, j < i.val → b[j]? = a[j]?
  live : Segment D b i.val ys
  above : ∀ j, i.val+ys.length ≤ j → b[j]? = a[j]?

theorem window {xs ys : List α} {w : Buffer α D}
    (h : Prefix a (⟨a,i⟩ : Buffer α D) xs) (hz : Prefix a w (xs ++ ys)) :
    Window a w.data i ys ∧ w.pos.val = i.val+ys.length := by
  have he : i.val = xs.length := h.cursor
  obtain ⟨hl,hr⟩ := segments hz.segment
  refine ⟨⟨hz.size,?_,by rw [he,← zero_add xs.length]; exact hr,?_⟩,?_⟩
  · intro j hj
    rw [he] at hj
    have hold : a[0+j]? = xs[j]? := h.segment.2 j hj
    simpa only [zero_add] using (hl.2 j hj).trans hold.symm
  · intro j hj
    exact hz.tail j (by rw [List.length_append,← he]; exact hj)
  · rw [hz.cursor,List.length_append,he]

end DyadicRank.Sieve.Pinned.Discovery.Pool
