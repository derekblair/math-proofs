import MathProofs.DyadicRank.MomentTwinTransposeRows
import MathProofs.DyadicRank.MomentPinDegree
import MathProofs.DyadicRank.MomentWidthArena

/-! Canonical columns from arbitrary raw rows. The filter over all
vertex IDs specifies the output order. Only the distinct neighbors
of a source are visited during the scatter. -/
noncomputable section
namespace DyadicRank.MomentTwin
open Cache.Slots.Deferred.Direct (arcCount arcCount_in arcCount_le)
open Finset Route Sieve.Pinned
variable {n : ℕ}

def transpose (B : Input n) : Input n × ℕ :=
  let b := Discovery.prepare B
  let t := scatterRows b.1 (List.finRange n)
  (column t.1,b.2+t.2+n*(height n+2))

theorem transpose_eq (B : Input n) (y : Fin n) :
    (transpose B).1 y = (List.finRange n).filter (fun x => decide (y ∈ B x)) :=
  scatterRows_read B (List.finRange n) y

theorem transpose_entries (B : Input n) : Arena.entries (transpose B).1 = arcCount B := by
  have h (y : Fin n) : ((transpose B).1 y).length = (sources B y).card := by
    rw [transpose_eq,← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
    apply congrArg Finset.card
    ext x
    simp [sources]
  simp only [Arena.entries,h]
  exact arcCount_in B

theorem transpose_length (B : Input n) : Arena.entries (transpose B).1 ≤ Arena.entries B :=
  (transpose_entries B).trans_le (arcCount_le B)

/-- The last term reserves a lookup and one list head per column. -/
def transposePrice (n e h : ℕ) :=
  (n+e)*(3*(h+1)+1)+n*(h+2) + (e*scatterRate h+n*scatterRowRate h) + n*(h+2)

theorem transpose_mono (n h : ℕ) {e f : ℕ} (he : e ≤ f) :
    transposePrice n e h ≤ transposePrice n f h := by
  unfold transposePrice
  gcongr

theorem transpose_bound (B : Input n) :
    (transpose B).2 ≤ transposePrice n (Arena.entries B) (Batch.bits n) := by
  have hs := scatterRows_cost B (List.nodup_finRange n)
  rw [Discovery.ids,List.length_finRange] at hs
  have ha : (∑ x, (B x).toFinset.card) ≤ Arena.entries B := arcCount_le B
  have hc : (Discovery.prepare B).2 ≤ (n+Arena.entries B)*Route.step n+n*(height n+2) :=
    Discovery.prepare_cost B
  have hd := MomentWidth.height_digits n
  dsimp only [transpose]
  rw [hs]
  refine (Nat.add_le_add_right (Nat.add_le_add hc
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ ha) _)) _).trans ?_
  dsimp only [transposePrice,Route.step,scatterRate,scatterRowRate]
  gcongr

end DyadicRank.MomentTwin
