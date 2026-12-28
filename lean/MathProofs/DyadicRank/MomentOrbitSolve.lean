import MathProofs.DyadicRank.MomentOrbitSurvey

/-! Reuse the sparse front and the shared solver. On acceptance
the selected table has at least one key, even after filtering. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Route Sparse Sieve
open Sieve.Pinned (Rows Role)
variable {n r p M z : ℕ}

def orbitProfile (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hr' : 1 ≤ r)
    (M : ℕ) (w : Rows n p) (e : Equiv.Perm (Fin n)) (old : BankWord n M p) :
    (Coordinate n p → ℤ) × ℕ :=
  let b := orbitSurvey N
  let d := b.1.1
  let a := probeBill α M w + (profileGuard M w).2 + b.1.2 + siteFee n p
  if pinGate d M w then
    let v := orbitPass α M b.2 N w e
    let t := runPins PrimeTable.framedTree A α o N hr hr' M w (orbitPins d M w v.1) old
    (restoreOrbit d M w v.1 t.1,a+testColumns M w+(keyPass M w).2+t.2+v.2)
  else (fun _ => 0,a)

theorem orbitJoint_le (A α r : ℕ) (N : Input n) {w : Rows n p} (e : Equiv.Perm (Fin n))
    (hw : ∀ j, small M (w j)) (hp : 3 ≤ p) (hg : pinGate (pinDegrees N) M w = true)
    (hz : orbitSize N M w e ≤ z) :
    let m := Arena.entries N
    let s := (orbitPins (pinDegrees N) M w (orbitKey N w e)).card
    sparseFront n m α M p + testLimit n p M + keyFee n p + pinsFast n A α m r M p s ≤
      pinBudget n A α m r M p z := by
  rw [orbitSize,ite_eq_left hg] at hz
  have hs := (orbitPins_le N hw (by omega) (orbitKey N w e)).trans hz
  exact Nat.add_le_add_left (pinsFast_affine n A α _ r M p (orbitPins_pos hw hg e) hs) _

theorem orbitReject_le (n A α m r M p z : ℕ) :
    sparseFront n m α M p ≤ pinBudget n A α m r M p z + orbitExtra n m p α M := by
  dsimp only [pinBudget]
  exact (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans
    (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)

end DyadicRank.Cache.Slots.Deferred.Direct
