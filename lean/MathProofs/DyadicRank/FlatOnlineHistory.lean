import MathProofs.DyadicRank.FlatOnlineBound

/-! A finite history starting with no handles, payload or bank.
Neither the final lengths nor the final address width is an input. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Online
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window)
theorem history (ops : List Op) (ho : positive ops) :
    let m := (need start ops).1
    let c := (need start ops).2
    let z := stop 0 m c
    let A := cursorWidth z
    let u := drive initialState ops
    Valid u.1 (ops.foldl Demand.next start) ∧
      u.1.slots = m ∧ u.1.bits = c ∧ u.1.data.size+1 = 2^A ∧
      u.2.1 ≤ ops.length*((20*A+27)*z+setup A 0 m c+editLimit m c) ∧
      u.2.2 ≤ 5*z := by
  obtain ⟨h,hm,hc⟩ := initial_valid.run ho
  have he := h
  obtain ⟨a,g⟩ := he
  change (drive initialState ops).1.slots = max 0 (need start ops).1 at hm
  change (drive initialState ops).1.bits = max 0 (need start ops).2 at hc
  rw [max_eq_right (Nat.zero_le _)] at hm hc
  have hs := g.size
  rw [hm,hc] at hs
  obtain ⟨hp,hk⟩ := initial_valid.cost ho (need start ops).1 (need start ops).2
    (Nat.zero_le _) (Nat.zero_le _) le_rfl le_rfl
  rw [charge_eq] at hp
  exact ⟨h,hm,hc,hs,hp,hk⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Online
