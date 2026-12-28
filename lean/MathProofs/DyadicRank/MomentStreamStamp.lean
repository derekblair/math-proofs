import MathProofs.DyadicRank.MomentSepRow
import MathProofs.DyadicRank.MomentPackedAddrBoot

/-! Stamp a target with the current row index. A stamp on an old
row never has to be cleared. The set of seen targets and the list
of future rows occur only in the invariant. -/
noncomputable section
namespace DyadicRank.MomentStream
open Arena (Word narrow_ok)
open Batch (bits lt_two_pow)
open MomentPacked (edit view edit_spec selfCode nullCode)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n : ℕ} {a : Bank} {x : Fin n} {xs : List (Fin n)} {s : Finset (Fin n)}

def label (a : Bank) (y : Fin n) := (view 0 n (bits n) a y).val

def Fresh (a : Bank) (xs : List (Fin n)) :=
  n * bits n ≤ a.size ∧ ∀ x ∈ xs, ∀ y : Fin n, label a y ≠ x.val

def Seen (a : Bank) (x : Fin n) (s : Finset (Fin n)) :=
  ∀ y : Fin n, label a y = x.val ↔ y ∈ s

theorem begin_row (h : Fresh a (x :: xs)) : Fresh a xs ∧ Seen a x ∅ := by
  exact ⟨⟨h.1,fun z hz => h.2 z (List.mem_cons_of_mem _ hz)⟩,
    fun y => by simp [h.2 x List.mem_cons_self y]⟩

theorem stamp (hf : Fresh a xs) (hx : x ∉ xs) (hs : Seen a x s) (y : Fin n) :
    Fresh (edit 0 y (selfCode x) a) xs ∧ Seen (edit 0 y (selfCode x) a) x (insert y s) := by
  obtain ⟨hw,he⟩ := edit_spec (k := 0) y (selfCode x) (a := a) (by simpa using hf.1)
  have hl (z : Fin n) : label (edit 0 y (selfCode x) a) z =
      if z = y then x.val else label a z := by
    have h : (selfCode x).val = x.val := narrow_ok _ _ (x.isLt.trans (lt_two_pow n))
    by_cases e : z = y <;> simp [label,he,e,h]
  refine ⟨⟨by rw [hw.size]; exact hf.1,fun z hz u => ?_⟩,fun z => ?_⟩
  · have hn : x.val ≠ z.val := fun e => hx ((Fin.ext e).symm ▸ hz)
    rw [hl]
    split
    · exact hn
    · exact hf.2 z hz u
  · rw [hl,Finset.mem_insert]
    by_cases e : z = y <;> simp [e,hs z]

theorem count_lt (s : Finset (Fin n)) : s.card < 2^bits n :=
  ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n)).trans_lt (lt_two_pow n)

theorem count_step (hs : Seen a x s) (y : Fin n) :
    Bits.adc (bits n) s.card 0 (if label a y = x.val then 0 else 1) =
      ((insert y s).card,bits n) := by
  by_cases h : y ∈ s
  · rw [ite_eq_left ((hs y).mpr h),Finset.insert_eq_of_mem h,
      Bits.adc_spec (bits n) s.card 0 0 (count_lt s) (by positivity) (by decide),Nat.add_zero,Nat.add_zero]
  · rw [ite_eq_right (mt (hs y).mp h),Finset.card_insert_of_notMem h,
      Bits.adc_spec (bits n) s.card 0 1 (count_lt s) (by positivity) (by decide),Nat.add_zero]

end DyadicRank.MomentStream
