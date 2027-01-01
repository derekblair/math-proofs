import MathProofs.DyadicRank.FlatSpoolSpread
import MathProofs.DyadicRank.FlatInPlaceAdapt

/-! The only pass which can write a blank is provisionTo.
The same footprint bounds the array length before and after both moves. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
open Arena (Word narrow)
open Slab (Bank)
open Cache.Slots.Deferred (cursorWidth)

def rearrange (m c j d live : ℕ) (s : Strip) :=
  let t := up (base 0 m c) (base 0 j d) s live
  let u := widen m (cursorWidth c) (cursorWidth d) t.1 j 0
  (u.1,t.2+u.2)

theorem rearrange_spec (m c j d live : ℕ) (b : Bank) :
    Same b (rearrange m c j d live b.toList) (reshape m c j d live b) := by
  obtain ⟨he,hs,hc⟩ := up_spec (base 0 m c) (base 0 j d) b live
  obtain ⟨hr,hl,hp⟩ := widen_spec m (cursorWidth c) (cursorWidth d)
    (right (base 0 m c) (base 0 j d) b live).1 j 0
  rw [hs] at hp
  simp only [rearrange,reshape,he]
  exact ⟨hr,hl.trans hs,add_cost hc hp⟩

def resize (m c j d live : ℕ) (s : Strip) :=
  if j = m ∧ d = c then (s,0) else
    let t := provisionTo (stop 0 j d) s
    let u := rearrange m c j d live t.1
    (u.1,t.2+u.2)

theorem resize_spec (m c j d live : ℕ) (b : Bank) :
    let t := resize m c j d live b.toList
    let u := adapt m c j d live b
    let z := stop 0 j d
    t.1 = u.1.toList ∧ u.1.size ≤ max b.size z ∧
      t.2 ≤ (3*z+(z-b.size)) + price (max b.size z)*u.2 := by
  by_cases h : j = m ∧ d = c
  · simp only [resize,adapt,ite_eq_left h]
    exact ⟨trivial,le_max_left _ _,Nat.zero_le _⟩
  · obtain ⟨he,hs,hc⟩ := rearrange_spec m c j d live (extend (stop 0 j d) b)
    rw [extend_size] at hs hc
    simp only [resize,adapt,ite_eq_right h,provision_eq]
    exact ⟨he,hs.le,Nat.add_le_add_left hc _⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
