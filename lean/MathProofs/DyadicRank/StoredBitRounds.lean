import MathProofs.DyadicRank.StoredBitPartitions
import MathProofs.DyadicRank.StoredBitMarking

/-! Sum nonuniform charges over the actual screened primes and grouped
partitions. Keep the local implementation obligations visible. -/
namespace DyadicRank.StoredBit.Shape

def rounds (s : Shape) (once : ℕ → ℕ) (body : ℕ → List ℕ → ℕ) :=
  (s.screened.map fun q => once q + ((partitions s.p).map (body q)).sum).sum

theorem rounds_le (s : Shape) (once : ℕ → ℕ) (body : ℕ → List ℕ → ℕ) {a b : ℕ}
    (ha : ∀ q ∈ s.screened, once q ≤ a)
    (hb : ∀ q ∈ s.screened, ∀ w : List ℕ, w.length = s.p → restricted w → body q w ≤ b) :
    s.rounds once body ≤ s.count * (a + s.p.factorial * b) := by
  rw [← s.screened_length]
  refine charge_list _ _ _ (fun q hq => Nat.add_le_add (ha q hq) ?_)
  refine (charge_list _ _ b ?_).trans (Nat.mul_le_mul_right _ (partitions_le _))
  intro w hw
  exact (mem_partitions _ _ |>.mp hw).elim (hb q hq w)

def budget (s : Shape) (once : ℕ → ℕ) (body : ℕ → List ℕ → ℕ) :=
  (PrimeTable.find 2 s.count).2 + s.rounds once body

def factor (p a b : ℕ) :=
  68 * heapFactor p ^ 4 + (p + 4) * (a + p.factorial * b)

/-- Charge every screening column as a whole step. The arguments a,b
are coefficients per prime and per grouped call respectively. -/
theorem budget_le (s : Shape) (once : ℕ → ℕ) (body : ℕ → List ℕ → ℕ)
    {Q a b : ℕ} (hp : 1 ≤ s.p) (hQ : 1 ≤ Q)
    (ha : ∀ q ∈ s.screened, once q ≤ a * Q * s.logSize ^ (s.p + 2))
    (hb : ∀ q ∈ s.screened, ∀ w : List ℕ, w.length = s.p → restricted w →
      body q w ≤ b * Q * s.logSize ^ (s.p + 2)) :
    s.budget once body ≤ factor s.p a b * Q * s.logSize ^ (s.p + 3) := by
  have hL := s.log_min
  have h₀ : (PrimeTable.find 2 s.count).2 ≤
      68 * heapFactor s.p ^ 4 * Q * s.logSize ^ (s.p + 3) := by
    refine s.mark_columns.trans ?_
    unfold unitSize
    rw [Nat.mul_pow, ← Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ hQ)
      (Nat.pow_le_pow_right (by omega) (by omega))
  have h₁ := (s.rounds_le once body ha hb).trans
    (Nat.mul_le_mul_right _ s.count_le)
  refine (Nat.add_le_add h₀ h₁).trans_eq ?_
  unfold factor
  rw [show s.p + 3 = s.p + 2 + 1 by rfl, pow_succ]
  ring

theorem budget_bits (s : Shape) (once : ℕ → ℕ) (body : ℕ → List ℕ → ℕ)
    {Q a b : ℕ} (hp : 1 ≤ s.p) (hQ : 1 ≤ Q)
    (ha : ∀ q ∈ s.screened, once q ≤ a * Q * s.logSize ^ (s.p + 2))
    (hb : ∀ q ∈ s.screened, ∀ w : List ℕ, w.length = s.p → restricted w →
      body q w ≤ b * Q * s.logSize ^ (s.p + 2)) :
    s.budget once body * s.tariff ≤
      (factor s.p a b * (600 * (16 * heapFactor s.p) ^ 7)) * Q * s.logSize ^ (s.p + 10) :=
  total_le (s.budget_le once body hp hQ ha hb) s.tariff_le

end DyadicRank.StoredBit.Shape
