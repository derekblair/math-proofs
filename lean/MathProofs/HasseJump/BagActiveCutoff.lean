import MathProofs.HasseJump.BagActiveTime
import MathProofs.HasseJump.BagPowerGrowth

/-! # Spending a fixed polynomial in the vertex count as well as the width allowance

The branch test divides a computed budget by three once per nonisolated
vertex. The fallback has the original approximation guarantee.
-/

namespace HasseJump.Frontier.Exact.Active
open HasseTreedepth Param
open Transfer.Traversal hiding allowance report pts_report

def allowance (d t n : ℕ) := Q (universeIndex t)^d * (n+1)^d

def test (d t : ℕ) (P : Poset) :=
  decide (1 ≤ thirds (allowance d t P.code.N) (vertices P).length)

theorem test_iff (d t : ℕ) (P : Poset) :
    test d t P = true ↔ 3^(vertices P).length ≤ allowance d t P.code.N := by
  rw [test,decide_eq_true_eq,thirds_eq,
    Nat.le_div_iff_mul_le (by positivity : 0 < 3^(vertices P).length),one_mul]

def bounded (d : ℕ) (x : Input) : Poset :=
  bif test d x.val.2.1 x.val.1 then x.val.1 else
    ⟨PosetCode.empty,PosetCode.isPoset_empty⟩

theorem bounded_power (d : ℕ) (x : Input) :
    3^(vertices (bounded d x)).length ≤ allowance d x.val.2.1 x.val.1.code.N := by
  unfold bounded
  cases h : test d x.val.2.1 x.val.1 with
  | false =>
    change 1 ≤ allowance d x.val.2.1 x.val.1.code.N
    unfold allowance Q
    exact Nat.succ_le_of_lt (by positivity)
  | true => exact (test_iff _ _ _).mp h

def report (d : ℕ) (x : Input) : BagReport :=
  bif test d x.val.2.1 x.val.1 then (x.val.2.1,bestTape (bounded d x)) else bagReport x

def guarded (d : ℕ) (P : Poset) : Solution := (jumpResult P,report d (selectInput P []))

def enabledAt (d : ℕ) (P : Poset) := test d (guess P.code) P

theorem guarded_eq (d : ℕ) (P : Poset) :
    guarded d P = bif enabledAt d P then joint P else solution P := by
  change (jumpResult P,report d (selectInput P [])) = _
  unfold report bounded
  change (jumpResult P,bif enabledAt d P then
    (guess P.code,bestTape (bif enabledAt d P then P else
      (⟨PosetCode.empty,PosetCode.isPoset_empty⟩ : Poset))) else decompose P) = _
  cases enabledAt d P <;> rfl

theorem guarded_spec (d : ℕ) (P : Poset) :
    let s := guarded d P
    verdict P s = (true,true) ∧ s.1 = jumpResult P ∧
      s.2.1 = guess P.code ∧ s.2.2.1 ≤ (decompose P).2.1 := by
  rw [guarded_eq]
  cases enabledAt d P with
  | false => exact ⟨verdict_solution P,rfl,rfl,le_rfl⟩
  | true =>
    exact ⟨(joint_spec P).1,rfl,rfl,(least_eq P).le.trans (decompose_bounds P).2.1⟩

def fits (d : ℕ) (P : Poset) :=
  3^(vertices P).length ≤ (Power.base P * (P.code.N+1))^d

theorem fits_exact (d : ℕ) (P : Poset) (h : fits d P) :
    enabledAt d P = true ∧ guarded d P = joint P := by
  let w := treewidth (HasseAdj P.code.rel)
  let i := universeIndex (guess P.code)
  have upper : w ≤ 5*(guess P.code+1) :=
    (decompose_bounds P).2.1.trans (decompose_bounds P).2.2.1
  have hi : w+2 ≤ i := by unfold i universeIndex; omega
  have step : Power.base P ≤ Q i :=
    (Nat.pow_le_pow_left (by omega : w+2 ≤ i+4) (w+1)).trans
      (Nat.pow_le_pow_right (by omega : 0 < i+4) (by omega : w+1 ≤ 2*i+4))
  have ok : enabledAt d P = true := by
    apply (test_iff _ _ _).mpr
    rw [allowance,← mul_pow]
    unfold fits at h
    exact h.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ step) d)
  exact ⟨ok,by rw [guarded_eq,ok] <;> rfl⟩

theorem fits_of_enabled (d : ℕ) (P : Poset) (h : enabledAt d P = true) :
    fits (73*d) P := by
  let w := treewidth (HasseAdj P.code.rel)
  have le : Q (universeIndex (guess P.code)) ≤ Power.base P ^ 73 := by
    change Q (universeIndex (guess P.code)) ≤ ((w+2)^(w+1))^73
    rw [← pow_mul,Nat.mul_comm (w+1)]
    exact (guess_budget P).1.trans ((Nat.le_succ _).trans (width_factor w))
  have bound := (test_iff d (guess P.code) P).mp h
  rw [allowance,← mul_pow] at bound
  rw [fits,pow_mul,mul_pow]
  exact bound.trans (Nat.pow_le_pow_left (Nat.mul_le_mul le
    (by simpa using (Nat.pow_le_pow_right (Nat.succ_pos P.code.N) (by decide : 1 ≤ 73)))) d)

theorem extends_old (d : ℕ) (P : Poset) (h : Power.active d P = true) :
    enabledAt d P = true := by
  have len : (vertices P).length ≤ P.code.N :=
    (List.length_filter_le _ _).trans_eq List.length_range
  apply (test_iff _ _ _).mpr
  have le := (Power.gate_iff d P.code.N (guess P.code)).mp h
  exact (Nat.pow_le_pow_right (by decide : 0 < 3) len).trans
    (le.trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < (P.code.N+1)^d)))

end HasseJump.Frontier.Exact.Active
