import MathProofs.HasseJump.BagMinimum

/-! # Exact search within the automatic solver's width allowance

The test uses the first successful guess. It divides its budget down
to avoid constructing a rejected power. The empty order is a bounded
input for the unused computation in a cost model charging both branches.
-/

namespace HasseJump.Frontier.Exact
open HasseTreedepth Param Transfer.Traversal

def thirds (b n : ℕ) := (List.range n).foldl (fun m _ => m / 3) b

theorem thirds_eq (b n : ℕ) : thirds b n = b / 3^n := by
  unfold thirds
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,ih,List.foldl_cons,List.foldl_nil,
      Nat.div_div_eq_div_mul,pow_succ]

def enough (n t : ℕ) := decide (1 ≤ thirds (Q (universeIndex t)) n)

theorem enough_iff (n t : ℕ) :
    enough n t = true ↔ 3^n ≤ Q (universeIndex t) := by
  rw [enough,decide_eq_true_eq,thirds_eq,Nat.le_div_iff_mul_le (by positivity : 0 < 3^n),
    one_mul]

def boundedOrder (x : Input) : Poset :=
  bif enough x.val.1.code.N x.val.2.1 then x.val.1 else
    ⟨PosetCode.empty,PosetCode.isPoset_empty⟩

theorem boundedOrder_power (x : Input) :
    3^(boundedOrder x).code.N ≤ Q (universeIndex x.val.2.1) := by
  unfold boundedOrder
  cases h : enough x.val.1.code.N x.val.2.1 with
  | false =>
    change 1 ≤ Q (universeIndex x.val.2.1)
    unfold Q
    exact Nat.one_le_pow _ _ (by omega)
  | true => exact (enough_iff _ _).mp h

def improve (x : Input) : BagReport :=
  bif enough x.val.1.code.N x.val.2.1 then
    (x.val.2.1,minimum (boundedOrder x)) else bagReport x

variable (P : Poset)

def enabled := enough P.code.N (guess P.code)

def adaptive : Solution := (jumpResult P,improve (selectInput P []))

theorem adaptive_eq :
    adaptive P = bif enabled P then optimal P else solution P := by
  change (jumpResult P,improve (selectInput P [])) = _
  unfold improve boundedOrder
  change (jumpResult P,bif enabled P then
    (guess P.code,minimum (bif enabled P then P else
      (⟨PosetCode.empty,PosetCode.isPoset_empty⟩ : Poset))) else decompose P) = _
  cases enabled P <;> rfl

theorem adaptive_spec :
    let s := adaptive P
    verdict P s = (true,true) ∧ s.1 = jumpResult P ∧
      s.2.1 = guess P.code ∧ s.2.2.1 ≤ (decompose P).2.1 := by
  rw [adaptive_eq]
  cases enabled P with
  | false => exact ⟨verdict_solution P,rfl,rfl,le_rfl⟩
  | true =>
    exact ⟨(optimal_spec P).1,rfl,rfl,(minimum_spec P).1.le.trans (decompose_bounds P).2.1⟩

/-- A sufficient condition using only the true width in the analysis.
The actual decision needs neither that width nor a supplied certificate. -/
theorem adaptive_exact
    (h : 3^P.code.N ≤ (treewidth (HasseAdj P.code.rel)+2)^
      (2*(treewidth (HasseAdj P.code.rel)+1))) :
    enabled P = true ∧ adaptive P = optimal P := by
  let w := treewidth (HasseAdj P.code.rel)
  let i := universeIndex (guess P.code)
  have upper : w ≤ 5*(guess P.code+1) :=
    (decompose_bounds P).2.1.trans (decompose_bounds P).2.2.1
  have le : w+2 ≤ i := by unfold i universeIndex; omega
  have step : (w+2)^(2*(w+1)) ≤ (i+4)^(2*i+4) :=
    (Nat.pow_le_pow_left (by omega : w+2 ≤ i+4) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have ok : enabled P = true := (enough_iff _ _).mpr (h.trans step)
  exact ⟨ok,by rw [adaptive_eq,ok] <;> rfl⟩

end HasseJump.Frontier.Exact
