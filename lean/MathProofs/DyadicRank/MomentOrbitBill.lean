import MathProofs.DyadicRank.MomentOrbitPositive
import MathProofs.DyadicRank.MomentWidthOutput

/-! The two permutation tables are supplied. Charge four permutation
reads and four trie lookups per raw arc, then one permutation read
and two signed reads per coordinate. The parallel updates assume
two alternating jump tables. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Route Sieve.Pinned
variable {n p : ℕ}

def orbitTestFee (n m p α M d : ℕ) :=
  let h := Batch.bits n
  let T := transfer h h
  let u := Batch.bits M
  m*(4*T+4*(d+1)+2)+(2+p)*n*(T+2*transfer α (u+1)+u+2)+1

def jumpFee (n : ℕ) :=
  let h := Batch.bits n
  let T := transfer h h
  n*(3*T+h*(6*T+h+1))

def orbitLookup (n p : ℕ) :=
  let h := Batch.bits n
  (2+p)*n*(2*transfer h h+h+2)

def orbitExtra (n m p α M : ℕ) :=
  orbitTestFee n m p α M (Batch.bits n) + jumpFee n + orbitLookup n p

def orbitPass (α M : ℕ) (b : Route.Panel n) (N : Input n) (w : Rows n p)
    (e : Equiv.Perm (Fin n)) : (Fin n → Fin n) × ℕ :=
  let ok := orbitTest b N w e
  let fee := orbitTestFee n (Arena.entries N) p α M (height n)
  (if ok then leastImage e else id,fee+(if ok then jumpFee n else 0)+orbitLookup n p)

theorem orbitPass_spec (α M : ℕ) (N : Input n) (w : Rows n p) (e : Equiv.Perm (Fin n)) :
    let a := orbitPass α M (Discovery.prepare N).1 N w e
    a.1 = orbitKey N w e ∧ a.2 ≤ orbitExtra n (Arena.entries N) p α M := by
  dsimp only [orbitPass,orbitExtra]
  refine ⟨rfl,Nat.add_le_add_right (Nat.add_le_add ?_ ?_) _⟩
  · have hh := MomentWidth.height_digits n
    dsimp only [orbitTestFee]
    gcongr
  · split
    · exact le_rfl
    · exact Nat.zero_le _

end DyadicRank.Cache.Slots.Deferred.Direct
