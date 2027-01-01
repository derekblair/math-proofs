import MathProofs.HasseJump.BagAdaptiveTime

/-! # The range of exact tape search with a fixed power of the allowance

The exponent is fixed when choosing the algorithm. On a rejected input
the expensive branch sees only the empty order. The guarantee concerns
the decision to run exact search, even when the fallback happens to
attain the optimum.
-/

namespace HasseJump.Frontier.Exact.Power
open HasseTreedepth Param
open Transfer.Traversal hiding solve solve_eq solve_time fpt_solve

def gate (d n t : ℕ) := decide (1 ≤ thirds (Q (universeIndex t)^d) n)

theorem gate_iff (d n t : ℕ) :
    gate d n t = true ↔ 3^n ≤ Q (universeIndex t)^d := by
  rw [gate,decide_eq_true_eq,thirds_eq,Nat.le_div_iff_mul_le (by positivity : 0 < 3^n),
    one_mul]

def target (d : ℕ) (x : Input) : Poset :=
  bif gate d x.val.1.code.N x.val.2.1 then x.val.1 else
    ⟨PosetCode.empty,PosetCode.isPoset_empty⟩

theorem target_bound (d : ℕ) (x : Input) :
    3^(target d x).code.N ≤ Q (universeIndex x.val.2.1)^d := by
  unfold target
  cases h : gate d x.val.1.code.N x.val.2.1 with
  | false =>
    change 1 ≤ Q (universeIndex x.val.2.1)^d
    unfold Q
    exact Nat.one_le_pow _ _ (Nat.pow_pos (by omega))
  | true => exact (gate_iff _ _ _).mp h

def output (d : ℕ) (x : Input) : BagReport :=
  bif gate d x.val.1.code.N x.val.2.1 then (x.val.2.1,minimum (target d x)) else bagReport x

def solve (d : ℕ) (P : Poset) : Solution := (jumpResult P,output d (selectInput P []))

def active (d : ℕ) (P : Poset) := gate d P.code.N (guess P.code)

theorem solve_eq (d : ℕ) (P : Poset) :
    solve d P = bif active d P then optimal P else solution P := by
  change (jumpResult P,output d (selectInput P [])) = _
  unfold output target
  change (jumpResult P,bif active d P then
    (guess P.code,minimum (bif active d P then P else
      (⟨PosetCode.empty,PosetCode.isPoset_empty⟩ : Poset))) else decompose P) = _
  cases active d P <;> rfl

theorem solve_one (P : Poset) : solve 1 P = adaptive P := by
  rw [solve_eq,adaptive_eq]
  simp only [active,enabled,gate,enough,pow_one]

theorem solve_spec (d : ℕ) (P : Poset) :
    let s := solve d P
    verdict P s = (true,true) ∧ s.1 = jumpResult P ∧
      s.2.1 = guess P.code ∧ s.2.2.1 ≤ (decompose P).2.1 := by
  rw [solve_eq]
  cases active d P with
  | false => exact ⟨verdict_solution P,rfl,rfl,le_rfl⟩
  | true =>
    exact ⟨(optimal_spec P).1,rfl,rfl,(minimum_spec P).1.le.trans (decompose_bounds P).2.1⟩

/-- The least guess consistent with the certified fivefold width bound. -/
def floorGuess (w : ℕ) := (w-1)/5

theorem floor_iff (w t : ℕ) : floorGuess w ≤ t ↔ w ≤ 5*(t+1) := by
  unfold floorGuess
  omega

theorem exact_of_width (d : ℕ) (P : Poset)
    (h : 3^P.code.N ≤ Q (universeIndex (floorGuess (treewidth (HasseAdj P.code.rel))))^d) :
    active d P = true ∧ solve d P = optimal P := by
  have lo : floorGuess (treewidth (HasseAdj P.code.rel)) ≤ guess P.code :=
    (floor_iff _ _).mpr ((decompose_bounds P).2.1.trans (decompose_bounds P).2.2.1)
  have ix := Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_left 5 (Nat.succ_le_succ lo)) 1) 1
  have ok : active d P = true := (gate_iff _ _ _).mpr
    (h.trans (Nat.pow_le_pow_left (Q_mono ix) d))
  exact ⟨ok,by rw [solve_eq,ok] <;> rfl⟩

theorem small (P : Poset) (h : P.code.N ≤ 39) : adaptive P = optimal P := by
  rw [← solve_one]
  refine (exact_of_width 1 P ?_).2
  rw [pow_one]
  have base : 3^39 ≤ Q (universeIndex 0) := by decide
  refine (Nat.pow_le_pow_right (by decide : 0 < 3) h).trans (base.trans (Q_mono ?_))
  unfold universeIndex
  omega

end HasseJump.Frontier.Exact.Power
