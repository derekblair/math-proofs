import MathProofs.HasseJump.BagBlocksMatching

/-! # Adding component search to the automatic report -/

namespace HasseJump.Frontier.Exact.Blocks
open HasseTreedepth Param
open Transfer.Traversal hiding report pts_report

/-- Nine pays for any one component of at most two vertices.
Only the number of components contributes an additional linear factor. -/
def budget (d t n : ℕ) := 9 * Active.allowance d t n

def check (d t : ℕ) (P : Poset) :=
  decide (1 ≤ thirds (budget d t P.code.N) (largest P))

theorem check_iff (d t : ℕ) (P : Poset) :
    check d t P = true ↔ 3^largest P ≤ budget d t P.code.N := by
  rw [check,decide_eq_true_eq,thirds_eq,
    Nat.le_div_iff_mul_le (by positivity : 0 < 3^largest P),one_mul]

theorem nine (d t n : ℕ) : 9 ≤ budget d t n := by
  unfold budget Active.allowance Q
  exact Nat.le_mul_of_pos_right _ (by positivity)

def bounded (d : ℕ) (x : Input) : Poset :=
  bif check d x.val.2.1 x.val.1 then x.val.1 else
    ⟨PosetCode.empty,PosetCode.isPoset_empty⟩

theorem bounded_power (d : ℕ) (x : Input) :
    3^largest (bounded d x) ≤ budget d x.val.2.1 x.val.1.code.N := by
  unfold bounded
  cases h : check d x.val.2.1 x.val.1 with
  | false =>
    change 1 ≤ budget d x.val.2.1 x.val.1.code.N
    exact (by decide : 1 ≤ 9).trans (nine _ _ _)
  | true => exact (check_iff _ _ _).mp h

def report (d : ℕ) (x : Input) : BagReport :=
  bif check d x.val.2.1 x.val.1 then (x.val.2.1,bestTape (bounded d x))
    else Active.report d x

def guarded (d : ℕ) (P : Poset) : Solution := (jumpResult P,report d (selectInput P []))

theorem guarded_eq (d : ℕ) (P : Poset) :
    guarded d P = bif check d (guess P.code) P then joint P else Active.guarded d P := by
  change (jumpResult P,report d (selectInput P [])) = _
  unfold report bounded
  change (jumpResult P,bif check d (guess P.code) P then
    (guess P.code,bestTape (bif check d (guess P.code) P then P else
      (⟨PosetCode.empty,PosetCode.isPoset_empty⟩ : Poset))) else
      Active.report d (selectInput P [])) = _
  cases check d (guess P.code) P <;> rfl

theorem guarded_spec (d : ℕ) (P : Poset) :
    let s := guarded d P
    verdict P s = (true,true) ∧ s.1 = jumpResult P ∧
      s.2.1 = guess P.code ∧ s.2.2.1 ≤ (Active.guarded d P).2.2.1 := by
  rw [guarded_eq]
  cases check d (guess P.code) P with
  | false =>
    obtain ⟨v,j,g,_⟩ := Active.guarded_spec d P
    exact ⟨v,j,g,le_rfl⟩
  | true =>
    refine ⟨(joint_spec P).1,rfl,rfl,?_⟩
    rw [Active.guarded_eq]
    cases Active.enabledAt d P with
    | false => exact (least_eq P).le.trans (decompose_bounds P).2.1
    | true => exact (least_eq P).le.trans (Active.least_eq P).ge

theorem preserves_exact (d : ℕ) (P : Poset)
    (h : (Active.guarded d P).2.2.1 = treewidth (HasseAdj P.code.rel)) :
    (guarded d P).2.2.1 = treewidth (HasseAdj P.code.rel) := by
  rw [guarded_eq]
  cases check d (guess P.code) P
  · exact h
  · exact least_eq P

theorem matching_exact (d n : ℕ) :
    guarded d (Active.matching n) = joint (Active.matching n) := by
  have ok : check d (guess (Active.matching n).code) (Active.matching n) = true :=
    (check_iff _ _ _).mpr
      ((Nat.pow_le_pow_right (by decide : 0 < 3) (matching_largest n)).trans (nine _ _ _))
  rw [guarded_eq,ok] <;> rfl

end HasseJump.Frontier.Exact.Blocks
