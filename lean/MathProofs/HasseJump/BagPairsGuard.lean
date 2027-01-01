import MathProofs.HasseJump.BagPairsRun

/-! # Testing the smaller alphabet before searching

On a failed division test even eager evaluation sees cutoff zero in
the unused branch. The earlier adaptive solver remains the fallback.
-/

namespace HasseJump.Frontier.Exact.Pairs
open HasseTreedepth Param
open Transfer.Traversal hiding report pts_report
open Slices (ceiling)
open District (shrink shrink_eq budget)

def check (d t : ℕ) (P : Poset) :=
  decide (1 ≤ shrink (budget d t P.code.N) (largest P (ceiling t)+2) (ceiling t+1))

theorem check_iff (d t : ℕ) (P : Poset) :
    check d t P = true ↔ (largest P (ceiling t)+2)^(ceiling t+1) ≤ budget d t P.code.N := by
  rw [check,decide_eq_true_eq,shrink_eq,
    Nat.le_div_iff_mul_le (by positivity : 0 < (largest P (ceiling t)+2)^(ceiling t+1)),one_mul]

def cutoff (d t : ℕ) (P : Poset) := bif check d t P then ceiling t else 0

theorem bounded_power (d t : ℕ) (P : Poset) :
    (largest P (cutoff d t P)+2)^(cutoff d t P+1) ≤ budget d t P.code.N + (largest P 0+2) := by
  unfold cutoff
  cases h : check d t P with
  | false =>
    change (largest P 0+2)^1 ≤ _
    rw [pow_one]
    exact Nat.le_add_left _ _
  | true => exact ((check_iff _ _ _).mp h).trans (Nat.le_add_right _ _)

def report (K d : ℕ) (x : Input) : BagReport :=
  bif check d x.val.2.1 x.val.1 then
    (x.val.2.1,bestTape x.val.1 (cutoff d x.val.2.1 x.val.1))
  else District.report K d x

def guarded (K d : ℕ) (P : Poset) : Solution := (jumpResult P,report K d (selectInput P []))

def active (d : ℕ) (P : Poset) := check d (guess P.code) P

theorem guarded_eq (K d : ℕ) (P : Poset) :
    guarded K d P = bif active d P then joint P (ceiling (guess P.code)) else
      District.guarded K d P := by
  change (jumpResult P,report K d (selectInput P [])) = _
  unfold report cutoff
  change (jumpResult P,bif active d P then
    (guess P.code,bestTape P (bif active d P then ceiling (guess P.code) else 0)) else
      District.report K d (selectInput P [])) = _
  cases active d P <;> rfl

theorem active_exact (P : Poset) :
    let s := joint P (ceiling (guess P.code))
    verdict P s = (true,true) ∧ s.1 = jumpResult P ∧
      s.2.1 = guess P.code ∧ s.2.2.1 = treewidth (HasseAdj P.code.rel) ∧
      s.2.2.2.length = 2*P.code.N+1 :=
  joint_spec P (ceiling (guess P.code)) ((decompose_bounds P).2.1.trans (decompose_bounds P).2.2.1)

theorem guarded_spec (K d : ℕ) (P : Poset) :
    let s := guarded K d P
    verdict P s = (true,true) ∧ s.1 = jumpResult P ∧
      s.2.1 = guess P.code ∧ s.2.2.1 ≤ (District.guarded K d P).2.2.1 := by
  obtain ⟨v,j,g,_⟩ := District.guarded_spec K d P
  rw [guarded_eq]
  cases active d P with
  | false => exact ⟨v,j,g,le_rfl⟩
  | true =>
    obtain ⟨ok,_,_,eq,_⟩ := active_exact P
    rw [verdict_eq] at v
    have pass : solutionBit P (District.guarded K d P) = true := (Prod.mk.inj v).1
    exact ⟨ok,rfl,rfl,eq.le.trans (solutionBit_bounds P pass).2.2⟩

theorem preserves_exact (K d : ℕ) (P : Poset)
    (h : (District.guarded K d P).2.2.1 = treewidth (HasseAdj P.code.rel)) :
    (guarded K d P).2.2.1 = treewidth (HasseAdj P.code.rel) := by
  rw [guarded_eq]
  cases active d P
  · exact h
  · exact (active_exact P).2.2.2.1

end HasseJump.Frontier.Exact.Pairs
