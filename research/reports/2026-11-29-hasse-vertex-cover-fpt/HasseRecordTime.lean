import HasseRecordBuild

/-! A bounded entry program retains its exponent through the paired
table traversal. The odometer bound and both loop lengths depend only
on the core length. -/
namespace HasseCounting.Stack.SampleSweep.SystemTables
open HasseVertexCoverFPT
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

def traversalFactor (h : ℕ) :=
  measureCost (4*h+2) (types (2*h)) + populateCost (orderCap h) 1

theorem traversalFactor_prim : Nat.Primrec traversalFactor := by
  unfold traversalFactor measureCost sweepTime populateCost Layout.buildCost
    orderCap HasseCounting.width types
  have ident : Nat.Primrec (fun x => x) := Nat.Primrec.id
  with_reducible repeat' first
    | exact Nat.Primrec.const _
    | exact ident
    | apply plus
    | apply HasseCounting.times
    | apply power

theorem traversalFactor_mono : Monotone traversalFactor := by
  intro i j le
  unfold traversalFactor measureCost sweepTime populateCost Layout.buildCost
    orderCap HasseCounting.width types
  gcongr
  omega

private theorem affine (a n c : ℕ) :
    a + populateCost n c ≤ (a + populateCost n 1)*(c+1) := by
  unfold populateCost Layout.buildCost
  poly_le

theorem traversal_bound {M r n h : ℕ} (hm : M ≤ 4*h+2) (hr : r ≤ types (2*h))
    (hn : n ≤ orderCap h) (c : ℕ) :
    measureCost M r + populateCost n c ≤ traversalFactor h * (c+1) := by
  refine (affine _ _ _).trans (Nat.mul_le_mul_right _ ?_)
  unfold traversalFactor measureCost sweepTime populateCost Layout.buildCost
  gcongr
  omega

noncomputable def traversalBudget (b : LocalBudget) : LocalBudget where
  time I := traversalFactor (Exec.core I).length * (b.time I + 1)
  factor k := traversalFactor (2*k) * (b.factor k + 1)
  degree := b.degree
  prim := HasseCounting.times
    (traversalFactor_prim.comp (HasseCounting.times (Nat.Primrec.const 2) Nat.Primrec.id))
    (plus b.prim (Nat.Primrec.const 1))
  bound := by
    intro I k hk
    have hh : (Exec.core I).length ≤ 2*k := by
      rw [(Exec.core_perm I).length_eq,Finset.length_toList]
      exact chosen_le hk
    rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul]
    exact Nat.mul_le_mul (traversalFactor_mono hh) (Nat.add_le_add (b.bound I k hk)
      (Nat.one_le_pow _ _ (Nat.succ_pos _)))

end HasseCounting.Stack.SampleSweep.SystemTables
