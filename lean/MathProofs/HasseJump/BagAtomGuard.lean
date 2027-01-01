import MathProofs.HasseJump.BagAtomTime

/-! # The largest affordable cutoff

The maximum defaults to zero. An explicit success test at the
chosen cutoff distinguishes an affordable optimum from a failed
search. Even if the list is empty the zero cutoff costs polynomial
time. At width zero this default already gives an exact answer.
-/

namespace HasseJump.Frontier.Exact.Atoms
open HasseTreedepth Param
open Transfer.Traversal hiding report pts_report
open Slices (ceiling)
open District (shrink shrink_eq budget)

def check (d t : ℕ) (P : Poset) (k : ℕ) :=
  decide (1 ≤ shrink (budget d t P.code.N) (largest P k+2) (k+1))

theorem check_iff (d t : ℕ) (P : Poset) (k : ℕ) :
    check d t P k = true ↔ allowance P k ≤ budget d t P.code.N := by
  rw [check,decide_eq_true_eq,shrink_eq,
    Nat.le_div_iff_mul_le (by positivity : 0 < (largest P k+2)^(k+1)),one_mul,allowance]

def cutoff (d t : ℕ) (P : Poset) :=
  maxList ((List.range (ceiling t+1)).filter (check d t P))

theorem bounded_power (d t : ℕ) (P : Poset) :
    allowance P (cutoff d t P) ≤ budget d t P.code.N + (largest P 0+2) := by
  unfold cutoff
  by_cases h : (List.range (ceiling t+1)).filter (check d t P) = []
  · rw [h]
    change (largest P 0+2)^1 ≤ _
    rw [pow_one]
    exact Nat.le_add_left _ _
  exact ((check_iff _ _ _ _).mp (List.mem_filter.mp (maxList_mem h)).2).trans (Nat.le_add_right _ _)

def report (K d : ℕ) (x : Input) : BagReport :=
  let l := cutoff d x.val.2.1 x.val.1
  let out := bestTape x.val.1 l
  bif decide (out.1 ≤ l) then (x.val.2.1,out) else Pairs.report K d x

def guarded (K d : ℕ) (P : Poset) : Solution := (jumpResult P,report K d (selectInput P []))

def active (d : ℕ) (P : Poset) := check d (guess P.code) P (scan P)

theorem active_iff (d : ℕ) (P : Poset) :
    active d P = true ↔ demand P ≤ budget d (guess P.code) P.code.N := by
  rw [active,check_iff,scan_eq,demand]

theorem cutoff_works (d : ℕ) (P : Poset) (ok : active d P = true) :
    treewidth (HasseAdj P.code.rel) ≤ cutoff d (guess P.code) P := by
  have le : treewidth (HasseAdj P.code.rel) ≤ ceiling (guess P.code) :=
    (decompose_bounds P).2.1.trans (decompose_bounds P).2.2.1
  rw [active,scan_eq] at ok
  exact le_maxList_of_mem (List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le le),ok⟩)

theorem guarded_eq (K d : ℕ) (P : Poset) :
    let l := cutoff d (guess P.code) P
    guarded K d P = if treewidth (HasseAdj P.code.rel) ≤ l then joint P l
      else Pairs.guarded K d P := by
  let l := cutoff d (guess P.code) P
  change (jumpResult P,bif decide (least P l ≤ l) then (guess P.code,bestTape P l) else
    Pairs.report K d (selectInput P [])) = if treewidth (HasseAdj P.code.rel) ≤ l then
      joint P l else Pairs.guarded K d P
  by_cases h : treewidth (HasseAdj P.code.rel) ≤ l
  · rw [if_pos h,decide_eq_true ((enabled_iff P l).mpr h)] <;> rfl
  rw [if_neg h,decide_eq_false (mt (enabled_iff P l).mp h)] <;> rfl

theorem guarded_spec (K d : ℕ) (P : Poset) :
    let s := guarded K d P
    verdict P s = (true,true) ∧ s.1 = jumpResult P ∧
      s.2.1 = guess P.code ∧ s.2.2.1 ≤ (Pairs.guarded K d P).2.2.1 := by
  obtain ⟨v,j,g,_⟩ := Pairs.guarded_spec K d P
  rw [guarded_eq]
  split
  · rename_i h
    obtain ⟨ok,_,_,eq,_⟩ := joint_spec P _ h
    rw [verdict_eq] at v
    have pass : solutionBit P (Pairs.guarded K d P) = true := (Prod.mk.inj v).1
    exact ⟨ok,rfl,rfl,eq.le.trans (solutionBit_bounds P pass).2.2⟩
  exact ⟨v,j,g,le_rfl⟩

theorem guarded_exact (K d : ℕ) (P : Poset)
    (h : active d P = true ∨
      ((Pairs.guarded K d P).2.2.1 = treewidth (HasseAdj P.code.rel) ∧
        (Pairs.guarded K d P).2.2.2.length = 2*P.code.N+1)) :
    (guarded K d P).2.2.1 = treewidth (HasseAdj P.code.rel) ∧
      (guarded K d P).2.2.2.length = 2*P.code.N+1 := by
  rw [guarded_eq]
  split
  · rename_i small
    exact (joint_spec P _ small).2.2.2
  rename_i large
  exact h.resolve_left fun ok => large (cutoff_works d P ok)

end HasseJump.Frontier.Exact.Atoms
