import MathProofs.DyadicRank.GrowthBlock
import MathProofs.DyadicRank.GrowthCounts

/-! A packed stream owns a block and a separate live cursor.
An array without padding occurs only in the prefix invariant. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Destination
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (advance advance_spec Segment)
variable {α : Type} {D : ℕ}

structure Buffer (α : Type) (D : ℕ) where
  block : Growth.Block α D
  pos : Word D

def empty (α : Type) (D : ℕ) : Buffer α D :=
  ⟨Growth.start α D,narrow D 0⟩

def put (w : Buffer α D) (x : α) : Buffer α D :=
  ⟨Growth.store w.block w.pos x,(advance D w.pos.val 1).1⟩

structure Stores (w : Buffer α D) (xs : List α) : Prop where
  cursor : w.pos.val = xs.length
  contents : ∃ a : Array α, Growth.Holds w.block a ∧ a.toList = xs

theorem empty_stores (α : Type) (D : ℕ) : Stores (empty α D) [] :=
  ⟨narrow_ok D 0 (by positivity),#[],Growth.start_holds α D,rfl⟩

variable {w : Buffer α D} {xs : List α}

theorem Stores.put (h : Stores w xs) (x : α) (hf : xs.length+1 < 2^D) :
    Stores (Destination.put w x) (xs ++ [x]) := by
  obtain ⟨a,ha,he⟩ := h.contents
  have hs : a.size = xs.length := by simpa using congrArg List.length he
  have hi := h.cursor.trans hs.symm
  refine ⟨?_,a.push x,Growth.store_spec ha w.pos x hi (by rw [hs]; exact hf),?_⟩
  · have hp := advance_spec (L := D) (x := w.pos.val) (y := 1) (by rw [h.cursor]; exact hf)
    exact hp.2.trans (by rw [h.cursor,List.length_append,List.length_cons,List.length_nil])
  · simp [he]

theorem Stores.segment (h : Stores w xs) : Segment D w.block.data 0 xs := by
  obtain ⟨a,ha,he⟩ := h.contents
  have hs : a.size = xs.length := by simpa using congrArg List.length he
  refine ⟨by rw [zero_add,← h.cursor]; exact w.pos.isLt,?_⟩
  intro i hi
  rw [zero_add,ha.read i (hi.trans_eq hs.symm),← he]
  simp

theorem Stores.totals (h : Stores w xs) :
    w.block.data.size = Growth.capacity xs.length ∧ w.block.meter = Growth.counts xs.length ∧
    Growth.Exact w.block.meter w.block.data.size ∧ w.block.data.size ≤ 2*xs.length ∧
    w.block.meter.peak ≤ 3*xs.length := by
  obtain ⟨a,ha,he⟩ := h.contents
  have hs : a.size = xs.length := by simpa using congrArg List.length he
  have hl := ha.live
  have hu := ha.bound
  rw [hs] at hl hu
  obtain ⟨hc,hm⟩ := ha.stats.recover hl hu
  rw [ha.size]
  exact ⟨hc,hm,ha.stats,hu,by have := ha.stats.overlap; omega⟩

end DyadicRank.Sieve.Pinned.Discovery.Destination
