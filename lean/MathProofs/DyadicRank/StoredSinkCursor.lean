import MathProofs.DyadicRank.StoredIssueFeed

/-! The cursor supplied to the source writer can have the width of
the common capacity. Changing that width does not move a valid write.
Both cursors may reach their exclusive limit on the last record. -/
noncomputable section
namespace DyadicRank.StoredSink
open Arena (Word)
open Batch (bits lt_two_pow)
open Cache.Slots.Deferred (advance_spec)
open StoredSource (push put_eq writeFee)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {A m t w : ℕ}

theorem step (ha : 0+t*w < 2^A) (i : Word (bits t)) (hi : i.val < t)
    (v : Word w) (d : Bank) :
    let u := push A 0 t i v d
    u.1 = MomentPacked.edit 0 (⟨i.val,hi⟩ : Fin t) v d ∧
    u.2.1.val = i.val+1 ∧ u.2.2 = writeFee A t w := by
  obtain ⟨hc,he⟩ := advance_spec (L := bits t) (x := i.val) (y := 1)
    ((show i.val+1 ≤ t from hi).trans_lt (lt_two_pow t))
  dsimp only [push]
  rw [put_eq ha i hi v d]
  refine ⟨rfl,he,?_⟩
  rw [hc]
  rfl

theorem resize (ha : 0+t*w < 2^A) (hm : m ≤ t) (i : Word (bits t)) (j : Word (bits m))
    (he : i.val = j.val) (hj : j.val < m) (v : Word w) (d : Bank) :
    let u := push A 0 t i v d
    let z := push A 0 m j v d
    u.1 = z.1 ∧ u.2.1.val = z.2.1.val ∧ u.2.1.val = i.val+1 ∧
      u.2.2 = writeFee A t w := by
  have hb : 0+m*w < 2^A := lt_of_le_of_lt (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ hm) _) ha
  obtain ⟨hi,hu,hc⟩ := step ha i (he.trans_lt (hj.trans_le hm)) v d
  obtain ⟨hk,hz,_⟩ := step hb j hj v d
  refine ⟨hi.trans (Eq.trans ?_ hk.symm),hu.trans ((congrArg (· + 1) he).trans hz.symm),hu,hc⟩
  simp only [MomentPacked.edit,he]

end DyadicRank.StoredSink
