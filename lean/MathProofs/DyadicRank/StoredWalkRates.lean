import MathProofs.DyadicRank.StoredWalkPrice

/-! Use the expensive word rate for the walk loops. The prime and CRT
counters already count individual columns, so charge them only for a
column and a word transfer. -/
noncomputable section
namespace DyadicRank.StoredWalk
open StoredBit
variable (s : Shape) (N : Graph s.n) (z : Pattern.Weight s.p s.n)

def extent := 1 + s.n + raw N + walks N + (s.p+2)*s.n
def perPrime (p : ℕ) := 13 + p.factorial*(96+81*p)

theorem round_le (q : ℕ) : service s N z q ≤ perPrime s.p * extent s N := by
  let d := extent s N
  have he := arcs_le N
  have hw : walks N ≤ d := by unfold d extent; omega
  have h₁ : 9 + 4*((s.p+2)*s.n) ≤ 13*d := by unfold d extent; omega
  have h₂ : 3*s.n + 3*arcs N + 29 + (61+81*s.p)*walks N ≤ (96+81*s.p)*d := by
    have h : 3*s.n + 3*arcs N + 29 ≤ 35*d := by unfold d extent; omega
    exact (Nat.add_le_add h (Nat.mul_le_mul_left (61+81*s.p) hw)).trans_eq (by ring)
  exact ((service_le s N z q).trans (charge_le ..)).trans
    ((Nat.add_le_add h₁ (Nat.mul_le_mul (partitions_le s.p) h₂)).trans_eq
      (by unfold d perPrime; ring))

def coarse :=
  setup N + 2*(s.n + raw N) + s.count*((s.p+2)*s.n) +
    (s.screened.map (service s N z)).sum

theorem count_prec : s.count ≤ s.precision := by
  have := s.unit_le.2.2.1
  unfold Shape.precision
  omega

theorem coarse_le : coarse s N z ≤ (22 + perPrime s.p) * extent s N * s.precision := by
  have h₁ : setup N + 2*(s.n + raw N) ≤ 21 * extent s N := by
    have := setup_le N
    unfold extent
    omega
  have h₂ := h₁.trans (Nat.le_mul_of_pos_right _ s.precision_pos)
  have h₃ := Nat.mul_le_mul (count_prec s)
    (show (s.p+2)*s.n ≤ extent s N by unfold extent; omega)
  have h₄ := (charge_list s.screened (service s N z) _ (fun q _ => round_le s N z q)).trans
    (Nat.mul_le_mul_right _ (s.screened_length.trans_le (count_prec s)))
  exact (Nat.add_le_add (Nat.add_le_add h₂ h₃) h₄).trans_eq (by ring)

def fine :=
  (PrimeTable.find 2 s.count).2 +
    s.pinCharge ((s.p+2)*s.n) (s.pairs (plan s N z (order s.p s.n)) (bank s N))

theorem fine_le : fine s N z ≤ 100 * extent s N * s.precision ^ 4 := by
  have h₁ : (PrimeTable.find 2 s.count).2 ≤ 68 * extent s N * s.precision ^ 4 := by
    have hu : s.unitSize ≤ s.precision := by unfold Shape.precision; omega
    exact s.mark_columns.trans (Nat.mul_le_mul
      (Nat.le_mul_of_pos_right _ (by unfold extent; omega)) (Nat.pow_le_pow_left hu _))
  have hd := s.unit_le.2.2.2
  rw [fine, Shape.pinCharge_eq]
  have h₂ := Pins.charge_le ((s.p+2)*s.n)
    (show s.digits + 1 ≤ s.precision by unfold Shape.precision; omega) (count_prec s)
  have h₃ := h₂.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32
    (show (s.p+2)*s.n+1 ≤ extent s N by unfold extent; omega)))
  exact (Nat.add_le_add h₁ h₃).trans_eq (by ring)

end DyadicRank.StoredWalk
