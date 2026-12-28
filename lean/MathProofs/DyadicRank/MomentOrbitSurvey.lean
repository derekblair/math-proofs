import MathProofs.DyadicRank.MomentOrbitBill

/-! Retain the raw panel until the symmetry test. On rejection by the
degree guard, skip the test along with the host and all prime work. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Route Sieve.Pinned
variable {n p : ℕ}

def orbitSurvey (N : Input n) : (PinDegrees n × ℕ) × Route.Panel n :=
  let b := Discovery.prepare N
  let t := buildPins b.1 (List.finRange n)
  ((⟨fun x => (Discovery.keys b.1 x).length,t.1⟩,b.2+n*pinRowFee n+t.2),b.1)

theorem orbitSurvey_eq (N : Input n) :
    orbitSurvey N = ((pinDegrees N,(surveyPins N).2),(Discovery.prepare N).1) := by
  exact congrArg (fun d : PinDegrees n => ((d,(surveyPins N).2),(Discovery.prepare N).1))
    (surveyPins_spec N).1

def orbitSize (N : Input n) (M : ℕ) (w : Rows n p) (e : Equiv.Perm (Fin n)) :=
  if pinGate (pinDegrees N) M w then orbitCap N M w (orbitKey N w e) else 0

theorem orbitSize_le (N : Input n) (M : ℕ) (w : Rows n p) (e : Equiv.Perm (Fin n)) :
    orbitSize N M w e ≤ min (pinSupport N M w) (pinCap n (Arena.entries N) p p) ∧
    orbitSize N M w e ≤ (2+p)*(fixedSites (orbitKey N w e)).card := by
  unfold orbitSize orbitCap
  split
  · exact ⟨min_le_left _ _,(min_le_right _ _).trans
      (Nat.mul_le_mul_right _ (Nat.add_le_add_left (middleHeads_le M w) 2))⟩
  · exact ⟨Nat.zero_le _,Nat.zero_le _⟩

end DyadicRank.Cache.Slots.Deferred.Direct
