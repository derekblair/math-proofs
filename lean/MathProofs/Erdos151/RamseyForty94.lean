import MathProofs.Erdos151.RamseyBonus94
import MathProofs.Erdos151.RamseyFloor117Limits

/-! The incidence floor no longer needs a mass bound or exclusion
of a spanning copy. Apply it to the remaining list at 131. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen

set_option synthInstance.maxSize 2048 in
theorem long40 {X : Point → Finset Point} {L : Point → Label}
    (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true) : 40 ≤ ∑ x, (L x).card := by
  have low := long39 long ok
  by_contra! few
  have s : (∑ x, (L x).card) = 39 := by omega
  let r := residual_of_layer ok
  have h := of_layer r ok
  have t := (price39 h (pair_floors ok r) long (three_at_39 long ok) s).1
  exact Bonus94.exclude h (pair_floors ok r) (six_pair_floor ok r) long t s

def forty131 := gain131.filter fun z => decide (40 ≤ z.2.2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem forty131_size : forty131.length = 22 ∧ forty131.Nodup := by decide +kernel

set_option synthInstance.maxSize 2048 in
theorem reduce_forty131 (test : Endpoint117 131 forty131) : Endpoint117 131 gain131 := by
  intro Y r out M inv listed shape degree p budget seven cuts price sat upper floor charge contacts
  cases ok : layerTest 9 6 30 118 134 Y M false with
  | false => rfl
  | true =>
    have long (a) := (inv.1.1.1.1.1 a).1
    have i : ((blank M).card,(once M).card,∑ x, (M x).card) ∈ forty131 :=
      List.mem_filter.mpr ⟨listed,decide_eq_true (long40 long ok)⟩
    exact ok.symm.trans (test Y r out M inv i shape degree p budget seven cuts price sat upper
      floor charge contacts)

end Erdos151.MarkSums
