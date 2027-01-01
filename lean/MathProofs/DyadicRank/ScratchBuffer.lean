import MathProofs.DyadicRank.CountCursor

/-! Reset just the cursor. The array may contain arbitrary old
values. Only the live prefix is related to the compact execution. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Scratch
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (advance advance_spec Segment)
variable {α : Type} {D : ℕ}

structure Buffer (α : Type) (D : ℕ) where
  data : Array α
  pos : Word D

def reset (D : ℕ) (a : Array α) : Buffer α D := ⟨a,narrow D 0⟩

def put (w : Buffer α D) (x : α) : Buffer α D :=
  ⟨w.data.setIfInBounds w.pos.val x,(advance D w.pos.val 1).1⟩

structure Tracks (w : Buffer α D) (xs : Array α) (c : Word D) : Prop where
  size : w.data.size = c.val
  cursor : w.pos.val = xs.size
  fits : xs.size ≤ c.val
  read : ∀ i, i < xs.size → w.data[i]? = xs[i]?

variable {w : Buffer α D} {xs : Array α} {c : Word D}

theorem reset_tracks {a : Array α} (hs : a.size = c.val) :
    Tracks (reset D a) #[] c := by
  refine ⟨hs,narrow_ok D 0 (by positivity),Nat.zero_le _,?_⟩
  exact fun i hi => (Nat.not_lt_zero i hi).elim

theorem Tracks.put (h : Tracks w xs c) (x : α) (hs : (xs.push x).size ≤ c.val) :
    Tracks (Scratch.put w x) (xs.push x) c := by
  refine ⟨by simp only [Scratch.put,Array.size_setIfInBounds,h.size],?_,hs,?_⟩
  · rw [Array.size_push] at hs ⊢
    change (advance D w.pos.val 1).1.val = _
    rw [h.cursor]
    exact (advance_spec (hs.trans_lt c.isLt)).2
  · intro i hi
    rw [Array.size_push] at hs hi
    have ha : xs.size < w.data.size := by rw [h.size]; exact hs
    change (w.data.setIfInBounds w.pos.val x)[i]? = _
    rw [h.cursor,Array.getElem?_setIfInBounds,ite_eq_left ha,Array.getElem?_push]
    by_cases he : i = xs.size
    · subst i
      simp
    · have hp : i < xs.size := by omega
      split_ifs <;> first | exact h.read i hp | omega

theorem Tracks.segment (h : Tracks w xs c) : Segment D w.data 0 xs.toList := by
  constructor
  · simpa using h.fits.trans_lt c.isLt
  · intro i hi
    simpa using h.read i (by simpa using hi)

end DyadicRank.Sieve.Pinned.Discovery.Scratch
