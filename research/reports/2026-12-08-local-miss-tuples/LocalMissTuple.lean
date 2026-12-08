import Lean.Elab.Tactic.Omega

namespace LocalMissTuple

-- Arithmetic consequences; the probability model and hereditary reduction are written.
theorem common_interval_budget (early late cap k : Nat)
    (he : early ≤ cap) (hl : late ≤ cap) (hk : 2 * cap < k) :
    early + late < k := by omega

theorem bounded_increments (f : Nat → Nat) (L : Nat) (h0 : f 0 = 0)
    (hs : ∀ j, f (j+1) ≤ f j + L) :
    ∀ j, f j ≤ j * L := by
  intro j
  induction j with
  | zero => simp [h0]
  | succ j ih =>
    rw [Nat.succ_mul]
    exact Nat.le_trans (hs j) (Nat.add_le_add_right ih L)

theorem scaled_charge (q cap a d k p : Nat)
    (hq : q ≤ 2 * cap) (hk : d * a * (2 * cap) ≤ p * k) :
    d * a * q ≤ p * k :=
  Nat.le_trans (Nat.mul_le_mul_left (d * a) hq) hk

theorem cap_closed (u : Nat → Nat) (u0 c : Nat) (h0 : u 0 ≤ u0)
    (hs : ∀ t, u (t+1) + 1 ≤ c * u t) :
    ∀ t, u t ≤ c^t * u0 := by
  intro t
  induction t with
  | zero => simpa using h0
  | succ t ih =>
    have hstep : u (t+1) ≤ c * u t := Nat.le_trans (Nat.le_add_right _ _) (hs t)
    have h := Nat.le_trans hstep (Nat.mul_le_mul_left c ih)
    rwa [← Nat.mul_assoc, ← Nat.pow_succ'] at h

theorem example_caps :
    (40*2-1 = (79 : Nat)) ∧ 40*79-1 = 3159 ∧ 40*3159-1 = 126359 := by decide

theorem example_hypergeom :
    (30856+3306+58 = (34220 : Nat)) ∧
    (3306*4+58*5)*3540 = 233*(6*34220) := by decide

end LocalMissTuple

#print axioms LocalMissTuple.common_interval_budget
#print axioms LocalMissTuple.bounded_increments
#print axioms LocalMissTuple.scaled_charge
#print axioms LocalMissTuple.cap_closed
#print axioms LocalMissTuple.example_caps
#print axioms LocalMissTuple.example_hypergeom
