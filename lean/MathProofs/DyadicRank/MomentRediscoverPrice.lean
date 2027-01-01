import MathProofs.DyadicRank.MomentRediscoverPlan

/-! Besides the original setup, pay for a new dictionary, a panel
and a comparison on every path, even if the extra candidate loses. -/
noncomputable section
namespace DyadicRank.MomentRediscover
open Batch (bits)
open MomentTwin (compareFee findPrice)
open Cache.Slots.Deferred.Direct (surveyPins surveyPins_spec)
open Route (Input)
open Sieve.Pinned.Discovery (prepare)
variable {n z : ℕ}

def extra (G : Input n) :=
  (MomentTwin.discover G).2 + (prepare G).2 + compareFee n (bits n)

def price (h n e : ℕ) :=
  findPrice n e h + MomentWidth.survey n e h + compareFee n h

set_option maxHeartbeats 1000000 in
theorem price_affine (h : ℕ) : MomentTwin.AffineCounts (price h) := by
  intro n e
  unfold price findPrice MomentTwin.transposePrice MomentTwin.namePrice MomentWidth.survey compareFee
  ring

def surcharge (h : ℕ) :=
  let f := price h
  f 0 0 + f 1 0 + f 0 1

theorem extra_bound (G : Input n) (hn : n+1 ≤ z) (he : Arena.entries G ≤ z) :
    extra G ≤ z*surcharge (bits n) := by
  let f := price (bits n)
  have hd := (MomentTwin.discover_spec G (le_refl (Arena.entries G))).2
  have hs : (prepare G).2 ≤ (surveyPins G).2 := by
    rw [(surveyPins_spec _).2]
    omega
  have ht := hs.trans (MomentTwin.survey_le (N := G) (le_refl (Arena.entries G)))
  have hx : extra G ≤ f n (Arena.entries G) :=
    Nat.add_le_add_right (Nat.add_le_add hd ht) _
  have ha := price_affine (bits n) n (Arena.entries G)
  refine hx.trans (((Nat.le_add_right _ _).trans_eq ha).trans ?_)
  rw [surcharge,Nat.mul_add z,Nat.mul_add z]
  exact Nat.add_le_add (Nat.add_le_add (Nat.le_mul_of_pos_left _ (by omega))
    (Nat.mul_le_mul_right _ (by omega))) (Nat.mul_le_mul_right _ he)

theorem variable_bound (G : Input n) (M p : ℕ) (hn : n+1 ≤ z) (hv : (panel G).volume ≤ z) :
    (panel G).volume*MomentTwin.rate (bits n) (bits M) p + (12*MomentWire.port n M p+1) ≤
      z*MomentFusion.rectangleRate (bits n) (bits M) p := by
  have hy := (MomentWire.port_le n M p).trans (MomentLocal.io_le hn _ _ _)
  have hz : 1 ≤ z := by omega
  rw [MomentFusion.rectangleRate,Nat.mul_add z]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hv)
    ((Nat.add_le_add (Nat.mul_le_mul_left 12 hy) hz).trans_eq (by ring))

end DyadicRank.MomentRediscover
