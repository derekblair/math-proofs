import MathProofs.DyadicRank.StoredWalkRates
import MathProofs.DyadicRank.StoredWalkRun

/-! Combine two rates without charging a whole inversion for each
full-adder column. This prices the stated counters and allowances.
It is not a simulation of all control and address computations. -/
noncomputable section
namespace DyadicRank.StoredWalk
open StoredBit
variable (s : Shape) (N : Graph s.n) (z : Pattern.Weight s.p s.n)

def smallRate := column s.machine s.machine.word + s.machine.word * transfer s.machine

theorem smallRate_le : smallRate s ≤ 14 * s.precision ^ 3 := by
  obtain ⟨_,hc,ht⟩ := width_bounds (w := s.machine.word) (A := s.machine.address)
    (ℓ := s.precision) (le_refl _) (le_refl _) s.precision_pos
  have hc' := hc.trans (Nat.mul_le_mul_left 12
    (Nat.pow_le_pow_right s.precision_pos (show 2 ≤ 3 by decide)))
  have hw := Nat.mul_le_mul_left (s.precision ^ 2) ht
  exact (Nat.add_le_add hc' hw).trans_eq (by ring)

theorem tariff_prec : s.tariff ≤ 600 * s.precision ^ 7 := by
  apply step_le (le_refl _) (le_refl _) s.precision_pos
  have := s.unit_le.2.2.2
  change s.digits ≤ 16 * s.unitSize
  omega

theorem fields_fit : Batch.bits s.M + 1 ≤ s.machine.word ∧ Batch.bits s.n ≤ s.machine.word := by
  have hm : Batch.bits s.M ≤ s.logSize := by unfold Shape.logSize; omega
  have hn := s.data_le.1
  have hu := s.unit_le.2.1
  have hp := s.precision_pos
  have h : s.precision ≤ s.machine.word := by
    change s.precision ≤ s.precision ^ 2
    rw [sq]
    exact Nat.le_mul_of_pos_right _ hp
  unfold Shape.precision at hp h
  omega

def priced := coarse s N z * s.tariff + fine s N z * smallRate s
def constant (p : ℕ) := 600 * (22 + perPrime p) + 1400

theorem priced_le : priced s N z ≤ constant s.p * extent s N * s.precision ^ 8 := by
  have h₁ := Nat.mul_le_mul (coarse_le s N z) (tariff_prec s)
  have h₂ : fine s N z * smallRate s ≤ 1400 * extent s N * s.precision ^ 7 :=
    (Nat.mul_le_mul (fine_le s N z) (smallRate_le s)).trans_eq (by ring)
  have h₃ := h₂.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right s.precision_pos (show 7 ≤ 8 by decide)))
  exact (Nat.add_le_add h₁ h₃).trans_eq (by unfold constant; ring)

theorem log_bound : priced s N z ≤
    (constant s.p * (16 * Shape.heapFactor s.p)^8) * extent s N * s.logSize ^ 8 := by
  refine (priced_le s N z).trans_eq ?_
  unfold Shape.precision Shape.unitSize
  rw [← Nat.mul_assoc 16, Nat.mul_pow]
  ring

theorem File.Valid.result {p n M : ℕ} {u : Sieve.Pinned.Discovery.Bitmap.Slab.Bank}
    {G : Graph n} {w : Pattern.Weight p n} (h : File.Valid M u G w) (hp : 0 < p) :
    let a := File.shape p n M u
    (∀ j, File.pin p n M u j = Pattern.target G w j) ∧
      (∑ x, File.pin p n M u (none,x)) = Raw.mass (Raw.maps (Pattern.edges p) G true) w ∧
      priced a G w ≤ (constant p * (16 * Shape.heapFactor p)^8) * extent a G * a.logSize ^ 8 :=
  ⟨h.pins hp, h.total hp none, log_bound _ _ _⟩

end DyadicRank.StoredWalk
