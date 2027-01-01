import URMDispatchTree

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch
variable {α : Type} {d : ℕ}

/-- Charge one site per test and the supplied footprint at a leaf.
The outer tree has the inner trees themselves at its leaves. -/
def sites (cost : α → ℕ) : {k : ℕ} → Panel α k → ℕ
  | _, .stop a => cost a
  | _, .test l r => sites cost l + sites cost r + 1

theorem build_sites (cost : α → ℕ) (c : ℕ) (f : ℕ → α)
    (same : ∀ i, cost (f i) = c) :
    sites cost (build d f) + 1 = 2^d*(c+1) := by
  induction d generalizing f with
  | zero => simp only [build,sites,same,pow_zero,one_mul]
  | succ d ih =>
    have l := ih (fun i => f (0+2*i)) (fun _ => same _)
    have r := ih (fun i => f (1+2*i)) (fun _ => same _)
    rw [build,sites,pow_succ,mul_right_comm (2^d) 2]
    omega

def footprint (d : ℕ) := 2^d * (2^d * 2) - 1

theorem grid_sites (f : ℕ → ℕ → α) :
    sites (sites (fun _ => 1)) (grid d f) = footprint d := by
  have inner (i : ℕ) : sites (fun _ => 1) (build d (f i)) = 2^d * 2 - 1 := by
    have h := build_sites (d := d) (fun _ => 1) 1 (f i) (fun _ => rfl)
    omega
  have size := build_sites (d := d) (sites (fun _ => 1)) (2^d * 2 - 1)
    (fun i => build d (f i)) inner
  have pos : 0 < 2^d * 2 := by positivity
  rw [Nat.sub_add_cancel pos] at size
  unfold grid footprint
  omega

def side (b : ℕ) := 2*(7*b+1)

theorem depth_limit (b : ℕ) : 2^depth b ≤ side b := by
  rw [depth,pow_succ',side]
  exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))

theorem footprint_limit (b : ℕ) :
    footprint (depth b) ≤ side b * (side b * 2) := by
  apply (Nat.sub_le _ 1).trans
  exact Nat.mul_le_mul (depth_limit b) (Nat.mul_le_mul_right 2 (depth_limit b))

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch.build_sites
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch.grid_sites
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch.depth_limit
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch.footprint_limit
