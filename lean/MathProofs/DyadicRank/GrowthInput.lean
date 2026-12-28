import MathProofs.DyadicRank.GrowthBlock
import MathProofs.DyadicRank.ForwardPrefix

/-! The forward stamp test gates the capacity test. A repeated
target increments only the count of raw input symbols. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Growth
open Arena (Word)
open Cache.Slots.Deferred (advance advance_spec)
open Neighbor (Buffer Marks mark tag)
open Packed (headWidth)
variable {n : ℕ}

structure Row (n : ℕ) where
  marks : Marks n
  block : Block (Fin n) (headWidth n)
  pos : Word (headWidth n)
  raw : ℕ

structure Aligned (r : Row n) (s : Buffer n × ℕ) : Prop where
  stamps : r.marks = s.1.marks
  block : Holds r.block s.1.data
  pos : r.pos = s.1.pos
  cursor : r.pos.val = s.1.data.size
  count : r.raw = s.2

def accept (x : Fin n) (r : Row n) (y : Fin n) : Row n :=
  if mark r.marks y = tag x then {r with raw := r.raw+1} else
    ⟨r.marks.setIfInBounds y.val (tag x),store r.block r.pos y,
      (advance (headWidth n) r.pos.val 1).1,r.raw+1⟩

variable {r : Row n} {s : Buffer n × ℕ}

theorem accept_spec (h : Aligned r s) (x y : Fin n)
    (hf : (Forward.accept x s y).1.data.size < 2^headWidth n) :
    Aligned (accept x r y) (Forward.accept x s y) := by
  by_cases he : mark s.1.marks y = tag x
  · have hr : mark r.marks y = tag x := by rw [h.stamps]; exact he
    simp only [accept,ite_eq_left hr,Forward.accept,Neighbor.takeKey,ite_eq_left he]
    exact ⟨h.stamps,h.block,h.pos,h.cursor,congrArg (· + 1) h.count⟩
  · simp only [Forward.accept,Neighbor.takeKey,ite_eq_right he,Array.size_push] at hf
    have ha : r.pos.val+1 < 2^headWidth n := by rw [h.cursor]; exact hf
    have hs := store_spec h.block r.pos y h.cursor hf
    simp only [accept,h.stamps,Forward.accept,Neighbor.takeKey,ite_eq_right he]
    refine ⟨rfl,hs,?_,?_,congrArg (· + 1) h.count⟩
    · change (advance (headWidth n) r.pos.val 1).1 = (advance (headWidth n) s.1.pos.val 1).1
      rw [h.pos]
    · change (advance (headWidth n) r.pos.val 1).1.val = (s.1.data.push y).size
      rw [(advance_spec ha).2,h.cursor,Array.size_push]

theorem fold_spec (h : Aligned r s) (x : Fin n) (ys : List (Fin n))
    (hf : (ys.foldl (Forward.accept x) s).1.data.size < 2^headWidth n) :
    Aligned (ys.foldl (accept x) r) (ys.foldl (Forward.accept x) s) := by
  induction ys generalizing r s with
  | nil => exact h
  | cons y ys ih =>
    rw [List.foldl_cons] at hf
    rw [List.foldl_cons,List.foldl_cons]
    exact ih (accept_spec h x y ((Forward.growth x ys (Forward.accept x s y)).2.trans_lt hf)) hf

end DyadicRank.Sieve.Pinned.Discovery.Growth
