import MathProofs.DyadicRank.CompactInsert
import MathProofs.DyadicRank.CompactRead

/-! Results of the metered operations, including the exact change
in occupied bits. Handles outside the pool cannot force a read. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction
open Arena (Word)
variable {m c i w : ℕ} {a : Pool m c}

theorem insert_spec (h : a.Fits) (hr : a.Room w) (x : Word w) :
    let t := a.insert x
    t.1.1 = some a.gap ∧ t.2 = a.insertCost w ∧ t.1.2.Fits ∧
      t.1.2.pos m = a.pos m+w ∧ t.1.2.read a.gap w = some x ∧
      ∀ j, j ≠ a.gap → ∀ v, t.1.2.read j v = a.read j v := by
  have hg := (gap_spec a).2.1 hr.2.1
  obtain ⟨e,r,_⟩ := place_spec h hr.2.1 hg x hr.1 hr.2.2
  have hp := e.edit.after hr.2.1
  rw [hg,add_zero] at hp
  have hf := e.fits h hr.2.1 (hr.2.2.trans (Nat.le_add_right _ _))
  rw [insert_eq h,ite_eq_left hr]
  exact ⟨rfl,rfl,hf,hp,r,fun _ hj => e.read hj⟩

theorem hit {x : Word w} (he : a.read i w = some x) :
    i < m ∧ 0 < w ∧ a.len i = w := by
  by_contra hn
  rw [Pool.read,ite_eq_right hn] at he
  cases he

theorem session (h : a.Fits) {x : Word w} (he : a.read i w = some x) :
    a.reader i w = (some x,readCost c i w) ∧
    a.retire i = ((true,a.close i),a.retireCost i) ∧
    (a.close i).Fits ∧ (a.close i).pos m+w = a.pos m ∧
    (∀ v, (a.close i).read i v = none) ∧
    ∀ j, j ≠ i → ∀ v, (a.close i).read j v = a.read j v := by
  obtain ⟨hi,hw,hl⟩ := hit he
  have hr := reader_eq a i w
  have hv : 0 < w ∧ a.len i = w := ⟨hw,hl⟩
  rw [he,ite_eq_left hi,ite_eq_left hv] at hr
  have ht := retire_eq h i
  rw [ite_eq_left hi,ite_eq_right (by omega : a.len i ≠ 0)] at ht
  obtain ⟨e,hp,_⟩ := close_spec h hi
  rw [hl] at hp
  exact ⟨hr,ht,close_fits h hi,hp,close_empty h hi,fun _ hj => e.read hj⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction
