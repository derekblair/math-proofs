import MathProofs.DyadicRank.MomentPinHistogram

/-! Run the existing duplicate-eliminating panel procedure once.
The incoming histogram uses one bounded update per distinct arc.
The row fee reserves initialization, lookup and storing both lengths. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Finset Route Sieve.Pinned
variable {n : ℕ}

def pinRowFee (n : ℕ) := 3*transfer (cursorWidth n) (cursorWidth n) + height n + 2

def surveyPins (N : Input n) : PinDegrees n × ℕ :=
  let b := Discovery.prepare N
  let t := buildPins b.1 (List.finRange n)
  (⟨fun x => (Discovery.keys b.1 x).length,t.1⟩,b.2+n*pinRowFee n+t.2)

def surveyLimit (n e : ℕ) :=
  (n+e)*Route.step n + n*(height n+2) + n*pinRowFee n + e*pinArcFee n

theorem surveyPins_spec (N : Input n) :
    (surveyPins N).1 = pinDegrees N ∧
    (surveyPins N).2 = (Discovery.prepare N).2+n*pinRowFee n+arcCount N*pinArcFee n := by
  obtain ⟨hi,hf⟩ := buildPins_spec N (List.nodup_finRange n)
  rw [Discovery.ids] at hi hf
  have he : (buildPins (Discovery.prepare N).1 (List.finRange n)).1 =
      fun y => (sources N y).card := funext hi
  dsimp only [surveyPins,pinDegrees,arcCount]
  rw [he,hf]
  exact ⟨congrArg (fun g => PinDegrees.mk g (fun y => (sources N y).card))
    (funext (Discovery.keys_length N)),rfl⟩

theorem surveyPins_le (N : Input n) :
    (surveyPins N).2 ≤ surveyLimit n (Arena.entries N) := by
  rw [(surveyPins_spec N).2]
  exact Nat.add_le_add (Nat.add_le_add_right (Discovery.prepare_cost N) _)
    (Nat.mul_le_mul_right _ (arcCount_le N))

end DyadicRank.Cache.Slots.Deferred.Direct
