import MathProofs.DyadicRank.CompactLayout

/-! Replace one directory cell. The equation for later offsets adds
the old length on the left, avoiding any truncated subtraction. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction
open Arena (narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank store store_spec)
variable {m c i j w : ℕ} {a b : Pool m c}

def Pool.replace (a : Pool m c) (i w : ℕ) (data : Bank) : Pool m c :=
  ⟨store (i*cursorWidth c) (narrow (cursorWidth c) w) a.table,data⟩

structure Edit (a b : Pool m c) (i w : ℕ) : Prop where
  size : b.table.size = a.table.size
  here : b.len i = w
  away : ∀ j, j ≠ i → b.len j = a.len j

theorem replace_spec (h : a.Fits) (hi : i < m) (hw : w ≤ c) (data : Bank) :
    Edit a (a.replace i w data) i w := by
  let d := cursorWidth c
  obtain ⟨e,r⟩ := store_spec (narrow d w) (h.addresses hi).1
  refine ⟨e.size,(congrArg Fin.val r).trans
    (narrow_ok _ _ (hw.trans_lt (Packed.vertex_fit c))),?_⟩
  intro j hj
  have hd : j*d+d ≤ i*d ∨ i*d+d ≤ j*d :=
    (lt_or_gt_of_ne hj).imp (cell_end d) (cell_end d)
  exact congrArg Fin.val (e.read hd)

theorem Edit.before (e : Edit a b i w) (hj : j ≤ i) : b.pos j = a.pos j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change b.pos j + b.len j = a.pos j + a.len j
    rw [ih (by omega),e.away j (by omega)]

theorem Edit.after (e : Edit a b i w) (hj : i < j) :
    b.pos j + a.len i = a.pos j + w := by
  induction j with
  | zero => omega
  | succ j ih =>
    change b.pos j + b.len j + a.len i = a.pos j + a.len j + w
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hlt
    · rw [e.before le_rfl,e.here,Nat.add_right_comm]
    · rw [e.away j hlt.ne']
      have hp := ih hlt
      omega

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction
