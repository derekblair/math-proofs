import HasseBankClock

/-! Shared budgets for a parameter-bounded number of operations at
quadratic cost in the sample width. -/
namespace HasseCounting.Stack.SampleSweep.LocalBudget
open HasseVertexCoverFPT

def combine (a b : LocalBudget) : LocalBudget where
  time I := a.time I + b.time I
  factor k := a.factor k + b.factor k
  degree := max a.degree b.degree
  prim := plus a.prim b.prim
  bound := by
    intro I k hk
    rw [Nat.add_mul]
    exact Nat.add_le_add (raise (a.bound I k hk) (Nat.succ_pos _) (le_max_left _ _))
      (raise (b.bound I k hk) (Nat.succ_pos _) (le_max_right _ _))

noncomputable def quadratic (f : ℕ → ℕ) (prim : Nat.Primrec f) (mono : Monotone f) :
    LocalBudget where
  time I := f (Exec.core I).length * (width I - 1 + 2)^2
  factor k := f (2*k) * (8*Reader.scale (2*k)^3+2)^2
  degree := 6
  prim := HasseCounting.times
    (prim.comp (HasseCounting.times (Nat.Primrec.const 2) Nat.Primrec.id))
    (power (plus Reader.width_primitive (Nat.Primrec.const 2)) (Nat.Primrec.const 2))
  bound := by
    intro I k hk
    have hh : (Exec.core I).length ≤ 2*k := by
      rw [(Exec.core_perm I).length_eq,Finset.length_toList]
      exact chosen_le hk
    let L := (encodeInput I).length+1
    let W := 8*Reader.scale (2*k)^3
    have hw : width I - 1 + 2 ≤ (W+2)*L^3 := by
      have le : width I ≤ W*L^3 := Reader.width_bound I hk
      have pos : 1 ≤ L^3 := Nat.one_le_pow _ _ (Nat.succ_pos _)
      rw [Nat.add_mul]
      omega
    calc
      _ ≤ f (2*k) * ((W+2)*L^3)^2 := Nat.mul_le_mul (mono hh) (Nat.pow_le_pow_left hw _)
      _ = f (2*k) * (W+2)^2 * L^6 := by ring

end HasseCounting.Stack.SampleSweep.LocalBudget
