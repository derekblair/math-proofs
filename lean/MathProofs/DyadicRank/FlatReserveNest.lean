import MathProofs.DyadicRank.FlatReserveRelease
import MathProofs.DyadicRank.FlatBoot

/-! A nested reservation leaves the earlier pool in place. When the
new directory becomes vacant the owner can recover the old frontier
without restoring the discarded payload. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
open Cache.Slots.Deferred (cursorWidth)
open Arena (Word narrow narrow_ok)
open Slab (Bank Window)
variable {A k m c s d : ℕ} {a : Pool m c} {b u : Bank}

theorem vacant_iff (a : Pool m c) : a.pos m = 0 ↔ ∀ j < m, a.len j = 0 := by
  constructor
  · intro hz j hj
    have hp := pos_sep a hj
    omega
  · intro h
    suffices he : ∀ j ≤ m, a.pos j = 0 from he m le_rfl
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih => rw [Pool.pos,ih (by omega),h j hj,add_zero]

theorem Image.nested (h : Image k a b) (hb : b.size+1 = 2^A)
    (hs : stop (stop k m c) s d < 2^A) :
    let l := stop k m c
    let r := stop l s d
    let t := init A l s d b
    t.1.1 = some (narrow A r) ∧ Image k a t.1.2 ∧
      Image l (boot s d).1 t.1.2 ∧ Window l r b t.1.2 := by
  obtain ⟨ht,hg,e,_⟩ := init_spec hb hs
  exact ⟨ht,h.keep e (Or.inl le_rfl),hg,e⟩

theorem Image.restored (h : Image k a b) {q : Pool s d}
    (hg : Image (stop k m c) q u)
    (e : Window (stop k m c) (stop (stop k m c) s d) b u)
    (hz : ∀ j < s, q.len j = 0)
    (top : Word A) (he : stop (stop k m c) s d = top.val) :
    let l := stop k m c
    let t := giveBack l s d top u
    Image k a u ∧ t.1.1 = true ∧ t.1.2.val = l ∧
      t.2 = (s*cursorWidth d,reserveFee A l s d+A+A+cursorWidth d) := by
  have hr := hg.giveBack_eq top he
  rw [ite_eq_left ((vacant_iff q).mpr hz)] at hr
  have hl : stop k m c ≤ stop (stop k m c) s d :=
    (Nat.le_add_right _ (s*cursorWidth d)).trans (Nat.le_add_right _ d)
  dsimp only
  rw [hr]
  exact ⟨h.keep e (Or.inl le_rfl),rfl,narrow_ok _ _ (hl.trans_lt (he.trans_lt top.isLt)),rfl⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
