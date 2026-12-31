import MathProofs.DyadicRank.StoredUniformTree
import MathProofs.DyadicRank.StoredCapacityAux

/-! Reservations for the append-only implementation. Preprocessing,
the screened modulus list, the control stack and output spans live
outside the per-prime suffix. This bounds the allocation ledger,
without asserting an implementation refinement. -/
noncomputable section
namespace DyadicRank.StoredUniform
open MomentLocal (quota quota_base)
open StoredCapacity (add_rate mul_rate)
open Route (Input)
variable {n e p r q : ℕ} [Fact q.Prime]

def extra (n e p r h : ℕ) :=
  (2*e+4*(n*r)+4*n)*(h+2)^2 + n*r*(2*h) +
  n*r*(4*h*p*(h+2)) + (n*r*10+e*r*18)*(h*p) + n*(24+7*p) + 6

def extraRate (p h : ℕ) :=
  10*(h+2)^2 + 2*h + 4*h*p*(h+2) + 28*(h*p) + (24+7*p) + 6

theorem extra_le (n e h : ℕ) (hr : 1 ≤ r) (hp : 3 ≤ p) :
    extra n e p r h ≤ quota n e r p * extraRate p h := by
  let Q := quota n e r p
  obtain ⟨hn,he⟩ := quota_base n e hr hp
  have hn' : n ≤ Q := (Nat.le_succ n).trans hn
  have h₁ : n*r ≤ Q := (Nat.mul_le_mul (Nat.le_succ n)
    ((show r ≤ r^2 by rw [sq]; exact Nat.le_mul_of_pos_right _ hr).trans
      (MomentGrid.square_le_scale hr hp))).trans (Nat.le_add_left _ _)
  have h₂ : e*r ≤ Q := Nat.le_add_right _ _
  have h₃ : 2*e+4*(n*r)+4*n ≤ Q*10 := by change n+1 ≤ Q at hn; change e ≤ Q at he; omega
  have h₄ : n*r*10+e*r*18 ≤ Q*28 := by omega
  have h₅ : 6 ≤ Q*6 := by change n+1 ≤ Q at hn; omega
  exact add_rate (add_rate (add_rate (add_rate (add_rate (mul_rate h₃ _)
    (Nat.mul_le_mul_right _ h₁)) (Nat.mul_le_mul_right _ h₁)) (mul_rate h₄ _))
    (Nat.mul_le_mul_right _ hn')) h₅

def heapRate (p h : ℕ) := extraRate p h + 2*h*(h+2)^p*rate p

def reserve (o : Order (Fin n)) (N : Input n) (p r q : ℕ) [Fact q.Prime] :=
  2308 + 2*((p+2)*n) + p.factorial *
    (extra n (Arena.entries N) p r (depth o) + bodies q N p (depth o) o.vertices 0)

theorem reserve_le (o : Order (Fin n)) (N : Input n) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (ha : bounded (Sparse.host N) r (depth o) o.vertices) :
    reserve o N p r q ≤ 2308 + 2*((p+2)*n) +
      p.factorial * (quota n (Arena.entries N) r p * heapRate p (depth o)) :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _
    (add_rate (extra_le n (Arena.entries N) (depth o) hr hp) (root_le (q := q) o N hp ha))) _

end DyadicRank.StoredUniform
