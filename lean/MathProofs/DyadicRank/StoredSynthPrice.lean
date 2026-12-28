import MathProofs.DyadicRank.StoredSynthDispatch

/-! Charge the walk survey, three logical tree passes, two
instruction transfers and the fit decision. These scheduled
units exclude physical addressing and the search on a miss. -/
namespace DyadicRank.StoredSynth
open Sieve.Pinned (coefficient walks circuit_degree)
open Sieve.Pinned.Discovery (nodes nodes_le rawCount limit walkRate testRate discover_le)
open Route (height)
variable {n p U : ℕ} {N : Fin n → List (Fin n)}

def prepare (N : Fin n → List (Fin n)) (p : ℕ) :=
  (Sieve.Pinned.Discovery.discover N p).2 + 3*nodes (target N p) +
    2*(baseline N p).code.length + 1

def surveyRate (n p : ℕ) :=
  2*Route.step n + (height n+2) + 1 + (height n+6) + (height n+4) + walkRate n + testRate n p

def setupRate (n p : ℕ) := surveyRate n p + 5*(1+2*coefficient p) + 1

theorem survey_bound (hp : 0 < p) (hn : n+1 ≤ U) (he : rawCount N ≤ U) (hw : walks N ≤ U) :
    limit N p ≤ U*surveyRate n p := by
  rw [limit,ite_eq_right hp.ne']
  have ha : n ≤ U := by omega
  have hb : 1 ≤ U := by omega
  have hs := Nat.mul_le_mul_right (Route.step n) (Nat.add_le_add ha he)
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add hs (Nat.mul_le_mul_right _ ha)) hb)
    (Nat.mul_le_mul_right _ ha)) (Nat.mul_le_mul_right _ he))
    (Nat.mul_le_mul_right _ hw)) (Nat.mul_le_mul_right _ hw)).trans_eq ?_
  unfold surveyRate
  ring

theorem prepare_bound (hp : 0 < p) (hn : n+1 ≤ U) (he : Arena.entries N ≤ U)
    (hw : walks N ≤ U) : prepare N p ≤ U*setupRate n p := by
  have hu : 1 ≤ U := by omega
  have hc := (discover_le N p).trans (survey_bound hp hn he hw)
  have hl := (circuit_degree N hp).trans
    (Nat.add_le_add hu (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hw)))
  have hf := (nodes_le (target N p)).trans ((target_size N p).le.trans hl)
  have ht := (baseline_spec N p).2.1.le.trans hl
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hc (Nat.mul_le_mul_left 3 hf))
    (Nat.mul_le_mul_left 2 ht)) hu).trans_eq ?_
  unfold setupRate
  ring

end DyadicRank.StoredSynth
