import MathProofs.DyadicRank.StoredLabelPrepare

/-! Read consecutive names out of the generated array. The
directory turns an interval into a raw file without scanning its
predecessors or being told the number of entries in the interval. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Label
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
open Lookup (Packed)
open Pool (ptr)

variable {n ids idx w i a raw : ℕ} {N : Rows} {b : Bank}

theorem consecutive (hp : Packed ids w b (List.range n)) (h : i+a ≤ n) :
    Packed (ids+w*i) w b (List.range' i a) := by
  intro j hj
  rw [List.length_range'] at hj
  rw [Nat.add_assoc,← Nat.mul_add,hp _ (by rw [List.length_range]; omega)]
  simp

def slice (ids idx w i a raw : ℕ) (b : Bank) :=
  Pool.gatherRows idx w a (ids+w*i) raw b

theorem slice_spec (hi : Pool.Index N (List.range n) idx w (idx+w*n) b)
    (hp : Packed ids w b (List.range n)) (h : i+a ≤ n)
    (he : ids+w*n ≤ idx) (hd : idx+w*n ≤ raw)
    (hr : raw+w*(Emit.serial N (List.range' i a)).length ≤ b.size) :
    let xs := List.range' i a
    let z := slice ids idx w i a raw b
    Window raw (raw+w*(Emit.serial N xs).length) b z.1 ∧
      Packed raw w z.1 (Emit.serial N xs) ∧ Packed (ids+w*i) w z.1 xs ∧
      z.2 ≤ Pool.gatherFee w a (volume N xs) := by
  have hs : List.range' i a ⊆ List.range n := by
    intro x hx
    rw [List.mem_range'_1] at hx
    exact List.mem_range.mpr (by omega)
  have hn := consecutive hp h
  have hl : ids+w*i+w*(List.range' i a).length ≤ raw := by
    rw [List.length_range',Nat.add_assoc,← Nat.mul_add]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _).trans
      (he.trans ((Nat.le_add_right ..).trans hd))
  have u := Pool.gather_spec (hi.restrict hs) hn hl hd hr
  rw [List.length_range'] at u
  exact ⟨u.1,u.2.1,hn.keep u.1 (.inl hl),u.2.2⟩

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Label
