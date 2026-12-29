import MathProofs.DyadicRank.MomentOrbitSingleBound

/-! Read the candidate at a supplied vertex once. Require that the
entire table has this label before starting the one-pin solver. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Route Sieve.Pinned
variable {n p α M : ℕ} {N : Input n} {w : Rows n p} {e : Equiv.Perm (Fin n)} {x : Fin n}

def siteScanFee (n : ℕ) :=
  let h := Batch.bits n
  let T := transfer h h
  T+n*(T+h+1)+1

def oneGate (α M : ℕ) (N : Input n) (w : Rows n p) (e : Equiv.Perm (Fin n)) (x : Fin n) :=
  let b := Discovery.prepare N
  let t := orbitPass α M b.1 N w e
  let k := t.1 x
  ((List.finRange n).all (fun y => decide (t.1 y = k)),b.2+t.2+siteScanFee n)

theorem oneGate_keys (α M : ℕ) (N : Input n) (w : Rows n p) (e : Equiv.Perm (Fin n)) (x : Fin n) :
    (oneGate α M N w e x).1 = true ↔ ∀ y, orbitKey N w e y = orbitKey N w e x := by
  simp only [oneGate,(orbitPass_spec α M N w e).1,List.all_eq_true,List.mem_finRange,
    true_implies,decide_eq_true_eq]

theorem oneGate_sound (h : (oneGate α M N w e x).1 = true) : EqualSites N w := by
  have hk := (oneGate_keys α M N w e x).mp h
  have hv := (orbitKey_spec N w e).2
  intro j a b
  exact (hv j a).trans ((congrArg (Sieve.Pinned.entry N w j) ((hk a).trans (hk b).symm)).trans
    (hv j b).symm)

def gateLimit (n m p α M : ℕ) :=
  let h := Batch.bits n
  (n+m)*(3*(h+1)+1)+n*(h+2)+orbitExtra n m p α M+siteScanFee n

theorem oneGate_le (α M : ℕ) (N : Input n) (w : Rows n p) (e : Equiv.Perm (Fin n)) (x : Fin n) :
    (oneGate α M N w e x).2 ≤ gateLimit n (Arena.entries N) p α M := by
  have hp : (Discovery.prepare N).2 ≤
      (n+Arena.entries N)*(3*(Batch.bits n+1)+1)+n*(Batch.bits n+2) := by
    refine (Discovery.prepare_cost N).trans ?_
    have hd := MomentWidth.height_digits n
    change (n+Arena.entries N)*(3*(height n+1)+1)+n*(height n+2) ≤ _
    gcongr
  exact Nat.add_le_add_right (Nat.add_le_add hp (orbitPass_spec α M N w e).2) _

end DyadicRank.Cache.Slots.Deferred.Direct
