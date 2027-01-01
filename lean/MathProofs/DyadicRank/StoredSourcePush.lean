import MathProofs.DyadicRank.StoredSourceSave

/-! The first write leaves all earlier slots intact and the
exclusive cursor fits even when the bank is full. -/
noncomputable section
namespace DyadicRank.StoredSource
open Arena (Word)
open Batch (bits lt_two_pow)
open Cache.Slots.Deferred (advance_spec)
open MomentPacked (view edit_spec)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {A k n w : ℕ} {d : Bank}

def Earlier (k n w i : ℕ) (d e : Bank) :=
  ∀ j : Fin n, j.val < i → view k n w e j = view k n w d j

theorem push_spec (ha : k+n*w < 2^A) (hd : k+n*w ≤ d.size)
    (i : Word (bits n)) (hi : i.val < n) (v : Word w) :
    let u := push A k n i v d
    Window k (k+n*w) d u.1 ∧ Earlier k n w i.val d u.1 ∧ Holds k n u.1 i.val v ∧
      u.2.1.val = i.val+1 ∧ u.2.2 = writeFee A n w := by
  let j : Fin n := ⟨i.val,hi⟩
  obtain ⟨hw,hv⟩ := edit_spec (a := d) (k := k) j v hd
  obtain ⟨hc,he⟩ := advance_spec (L := bits n) (x := i.val) (y := 1)
    ((show i.val+1 ≤ n from hi).trans_lt (lt_two_pow n))
  dsimp only [push]
  rw [put_eq ha i hi v d]
  refine ⟨hw,?_,?_,he,?_⟩
  · intro l hl
    have hne : l ≠ j := fun h => (Nat.ne_of_lt hl) (congrArg Fin.val h)
    rw [hv,Function.update_of_ne hne]
  · intro _
    rw [hv,Function.update_self]
  · rewrite [hc]; rfl

end DyadicRank.StoredSource
