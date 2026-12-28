import MathProofs.DyadicRank.FlatInPlaceFixed
import MathProofs.DyadicRank.FlatReserveWidth

/-! Exact acceptance on a dirty fixed array. Neither the two
maxima nor the list of future commands are used by the guard. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window load store)
variable {ops : List Op} {b : Bank} {A : ℕ}

theorem fixed_iff (b : Bank) (ho : positive ops) :
    (fixed (beginAt b) ops).1.1 = true ↔ footprint ops ≤ b.size := by
  obtain ⟨_,hm,hc,_⟩ := history b ho
  have h : Valid (beginAt b) start := initial_valid b
  have g := (h.fixed_eq ho).1
  unfold span at g
  rw [hm,hc] at g
  exact g

theorem fixed_width (hb : b.size+1 = 2^A) (ho : positive ops) :
    (fixed (beginAt b) ops).1.1 = true ↔ cursorWidth (footprint ops) ≤ A := by
  rw [fixed_iff b ho]
  constructor
  · intro he
    exact Nat.clog_le_of_le_pow ((Nat.succ_le_succ he).trans_eq hb)
  · intro he
    have ht := (Packed.vertex_fit (footprint ops)).trans_le
      (Nat.pow_le_pow_right (by decide) he)
    rw [← hb] at ht
    exact Nat.le_of_lt_succ ht

theorem fixed_spec (ho : positive ops) (hs : footprint ops ≤ b.size) :
    let u := fixed (beginAt b) ops
    u.1.1 = true ∧ u.1.2 = (drive (beginAt b) ops).1 ∧
      Window 0 (footprint ops) b u.1.2.data ∧ u.2 ≤ allowance ops ∧
      (drive (beginAt b) ops).2.2 = 0 := by
  have he := (fixed_iff b ho).mpr hs
  have h : Valid (beginAt b) start := initial_valid b
  obtain ⟨hr,hp⟩ := (h.fixed_eq ho).2 he
  obtain ⟨_,_,_,f,hk,hq⟩ := history b ho
  refine ⟨he,hr,?_,hp.trans_le hq,hk.trans (Nat.sub_eq_zero_of_le hs)⟩
  rw [hr]
  exact f.fixed hs

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace
