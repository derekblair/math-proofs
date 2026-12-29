import MathProofs.DyadicRank.CompactShift
import MathProofs.DyadicRank.SlabSupply

/-! Two fixed bit arrays. Directory cell i holds the payload length
at handle i, or zero for a vacancy. Prefix sums give all addresses. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank)
open Arena (Word)
variable {m c i j : ℕ}

structure Pool (m c : ℕ) where
  table : Bank
  data : Bank

def Pool.len (a : Pool m c) (i : ℕ) :=
  (Slab.load (cursorWidth c) (i*cursorWidth c) a.table).val

def Pool.pos (a : Pool m c) : ℕ → ℕ
  | 0 => 0
  | i+1 => a.pos i + a.len i

structure Pool.Fits (a : Pool m c) : Prop where
  table : a.table.size = m*cursorWidth c
  data : a.data.size = c
  bound : a.pos m ≤ c

def Pool.read (a : Pool m c) (i w : ℕ) : Option (Word w) :=
  if i < m ∧ 0 < w ∧ a.len i = w then some (Slab.load w (a.pos i) a.data) else none

theorem pos_mono (a : Pool m c) : Monotone a.pos := by
  apply monotone_nat_of_le_succ
  intro k
  change a.pos k ≤ a.pos k + a.len k
  exact Nat.le_add_right _ _

theorem pos_sep (a : Pool m c) (h : i < j) : a.pos i + a.len i ≤ a.pos j :=
  pos_mono a (show i+1 ≤ j from h)

theorem cell_end (d : ℕ) (h : i < j) : i*d+d ≤ j*d := by
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ h

theorem Pool.Fits.addresses {a : Pool m c} (h : a.Fits) (hi : i < m) :
    i*cursorWidth c+cursorWidth c ≤ a.table.size ∧
    i*cursorWidth c+cursorWidth c < 2^cursorWidth (m*cursorWidth c) ∧
    a.pos i+a.len i ≤ a.data.size ∧ a.pos i+a.len i < 2^cursorWidth c := by
  have hd := cell_end (cursorWidth c) hi
  have he := (pos_sep a hi).trans h.bound
  exact ⟨hd.trans_eq h.table.symm,hd.trans_lt (Packed.vertex_fit _),
    he.trans_eq h.data.symm,he.trans_lt (Packed.vertex_fit _)⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction
