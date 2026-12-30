import MathProofs.DyadicRank.MomentOrbitSolve

/-! A supplied permutation can fail either test. Correctness is
unconditional in the choice of permutation. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Route Sparse Sieve
open Sieve.Pinned (Rows Role)
variable {n r p z : ℕ}

set_option maxHeartbeats 1000000 in
theorem orbitProfile_spec (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hr' : 1 ≤ r) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 3 ≤ p)
    (e : Equiv.Perm (Fin n)) (old : BankWord n M p) (hz : orbitSize N M w e ≤ z) :
    let y := orbitProfile A α o N hr hr' M w e old
    let m := Arena.entries N
    y.1 = (fun j => Pinned.entry N w j.1 j.2) ∧
      y.2 ≤ pinBudget n A α m r M p z + orbitExtra n m p α M := by
  have ha := sparseFront_le α N hw
  by_cases hg : pinGate (pinDegrees N) M w = true
  · obtain ⟨hv,hu⟩ := orbitPass_spec α M N w e
    obtain ⟨he,hc⟩ := runPins_fast A α o N hr hr' hn M w hm hw hp
      (orbitPins (pinDegrees N) M w (orbitKey N w e)) old
    dsimp only [orbitProfile]
    rw [orbitSurvey_eq,ite_eq_left hg]
    dsimp only
    rw [hv,(keyPass_spec M w).2.2,he]
    have hb := Nat.add_le_add_right (Nat.add_le_add ha (testColumns_le hw)) (keyFee n p)
    exact ⟨restoreOrbit_eq hw (orbitKey_spec N w e) hg,
      Nat.add_le_add ((Nat.add_le_add hb hc).trans (orbitJoint_le A α r N e hw hp hg hz)) hu⟩
  · simp only [orbitProfile,orbitSurvey_eq,ite_eq_right hg]
    exact ⟨funext (fun j => (pinGate_zero N hw hg j).symm),
      ha.trans (orbitReject_le n A α _ r M p z)⟩

def writeOrbit (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hr' : 1 ≤ r)
    (M : ℕ) (w : Rows n p) (e : Equiv.Perm (Fin n)) (old : BankWord n M p) :=
  sendProfile M (orbitProfile A α o N hr hr' M w e old)

end DyadicRank.Cache.Slots.Deferred.Direct
