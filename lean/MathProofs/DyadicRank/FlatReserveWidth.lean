import MathProofs.DyadicRank.FlatReserve
import MathProofs.DyadicRank.CompactSize

/-! The excluded end must fit in a cursor. At a fixed base the
smallest admissible capacities also minimize the address width. -/
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
open Cache.Slots.Deferred (cursorWidth)

theorem reserve_width (A k m c : ℕ) :
    (reserve A k m c).1 ≠ none ↔ cursorWidth (k+m*cursorWidth c+c) ≤ A := by
  rw [reserve_eq]
  constructor
  · intro h
    have he : k+m*cursorWidth c+c < 2^A := by
      by_contra hn
      rw [ite_eq_right hn] at h
      exact h rfl
    exact Nat.clog_le_of_le_pow he
  · intro h
    have he := (Packed.vertex_fit (k+m*cursorWidth c+c)).trans_le
      (Nat.pow_le_pow_right (by decide) h)
    rw [ite_eq_left he]
    exact fun e => by cases e

theorem trace_width (A k : ℕ) (ops : List Op) :
    (∃ m c, (reserve A k m c).1 ≠ none ∧ accepts (boot m c).1 ops) ↔
      positive ops ∧ cursorWidth
        (k+(need start ops).1*cursorWidth (need start ops).2+(need start ops).2) ≤ A := by
  constructor
  · rintro ⟨m,c,hr,ha⟩
    obtain ⟨hp,hm,hc⟩ := (capacity_iff m c ops).mp ha
    have hd : cursorWidth (need start ops).2 ≤ cursorWidth c :=
      Nat.clog_mono_right 2 (Nat.succ_le_succ hc)
    have he := Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul hm hd) k) hc
    exact ⟨hp,(Nat.clog_mono_right 2 (Nat.succ_le_succ he)).trans
      ((reserve_width A k m c).mp hr)⟩
  · rintro ⟨hp,hw⟩
    refine ⟨(need start ops).1,(need start ops).2,?_,?_⟩
    · exact (reserve_width _ _ _ _).mpr hw
    · exact (capacity_iff _ _ ops).mpr ⟨hp,le_rfl,le_rfl⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
