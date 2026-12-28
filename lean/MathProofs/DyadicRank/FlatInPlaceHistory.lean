import MathProofs.DyadicRank.FlatInPlaceRun

/-! The maxima come from the length model. From an empty bank
both the final array length and the number of pushes equal its span. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window load store)
open Online (State)
variable {ops : List Op}

def beginAt (b : Bank) : State := ⟨0,0,b⟩

def footprint (ops : List Op) := stop 0 (need start ops).1 (need start ops).2

def allowance (ops : List Op) :=
  ops.length*rate (need start ops).1 (need start ops).2

theorem history (b : Bank) (ho : positive ops) :
    let u := drive (beginAt b) ops
    Valid u.1 (ops.foldl Demand.next start) ∧
      u.1.slots = (need start ops).1 ∧ u.1.bits = (need start ops).2 ∧
      Extent (footprint ops) b u.1.data ∧ u.2.2 = footprint ops-b.size ∧
      u.2.1 ≤ allowance ops := by
  obtain ⟨h,hm,hc,f,hu,hp⟩ := (initial_valid b).run ho
  change _ = max 0 (need start ops).1 at hm
  change _ = max 0 (need start ops).2 at hc
  rw [max_eq_right (Nat.zero_le _)] at hm hc
  unfold span at f hu
  rw [hm,hc] at f hu hp
  exact ⟨h,hm,hc,f,hu,hp⟩

theorem from_zero (ho : positive ops) :
    let u := drive (beginAt #[]) ops
    u.1.data.size = footprint ops ∧ u.2.2 = footprint ops ∧
      u.2.1+u.2.2 ≤ allowance ops+footprint ops := by
  obtain ⟨_,_,_,f,hu,hp⟩ := history #[] ho
  have hs := f.size
  change _ = max 0 (footprint ops) at hs
  change _ = footprint ops-0 at hu
  rw [max_eq_right (Nat.zero_le _)] at hs
  rw [Nat.sub_zero] at hu
  exact ⟨hs,hu,Nat.add_le_add hp hu.le⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace
