import MathProofs.HasseJump.BagDistrictTime

/-! # Comparing a power of a component size without constructing it

All quotients are smaller than or equal to the initial budget. If
the test fails we use the empty order in the unused branch and keep
the whole preceding adaptive report.
-/

namespace HasseJump.Frontier.Exact.District
open HasseTreedepth Param
open Transfer.Traversal hiding report pts_report
open Slices (ceiling)

def shrink (b a e : ℕ) := (List.range e).foldl (fun m _ => m / a) b

theorem shrink_eq (b a e : ℕ) : shrink b a e = b / a^e := by
  unfold shrink
  induction e with
  | zero => simp
  | succ e ih =>
    rw [List.range_succ,List.foldl_append,ih,List.foldl_cons,List.foldl_nil,
      Nat.div_div_eq_div_mul,pow_succ]

def budget (d t n : ℕ) := (Q (universeIndex t) + n + 1)^d

def check (d t : ℕ) (P : Poset) :=
  decide (1 ≤ shrink (budget d t P.code.N) (Blocks.largest P+1) (ceiling t+1))

theorem check_iff (d t : ℕ) (P : Poset) :
    check d t P = true ↔ (Blocks.largest P+1)^(ceiling t+1) ≤ budget d t P.code.N := by
  rw [check,decide_eq_true_eq,shrink_eq,
    Nat.le_div_iff_mul_le (by positivity : 0 < (Blocks.largest P+1)^(ceiling t+1)),one_mul]

def bounded (d : ℕ) (x : Input) : Poset :=
  bif check d x.val.2.1 x.val.1 then x.val.1 else
    ⟨PosetCode.empty,PosetCode.isPoset_empty⟩

theorem bounded_power (d : ℕ) (x : Input) :
    (Blocks.largest (bounded d x)+1)^(ceiling x.val.2.1+1) ≤
      budget d x.val.2.1 x.val.1.code.N := by
  unfold bounded
  cases h : check d x.val.2.1 x.val.1 with
  | false =>
    change 1^(ceiling x.val.2.1+1) ≤ budget d x.val.2.1 x.val.1.code.N
    rw [one_pow,budget]
    exact Nat.one_le_pow _ _ (Nat.succ_pos _)
  | true => exact (check_iff _ _ _).mp h

def report (K d : ℕ) (x : Input) : BagReport :=
  bif check d x.val.2.1 x.val.1 then
    (x.val.2.1,bestTape (bounded d x) (ceiling x.val.2.1))
  else Slices.adaptiveReport K d x

def guarded (K d : ℕ) (P : Poset) : Solution := (jumpResult P,report K d (selectInput P []))

def active (d : ℕ) (P : Poset) := check d (guess P.code) P

theorem guarded_eq (K d : ℕ) (P : Poset) :
    guarded K d P = bif active d P then automaticJoint P else Slices.adaptive K d P := by
  change (jumpResult P,report K d (selectInput P [])) = _
  unfold report bounded
  change (jumpResult P,bif active d P then
    (guess P.code,bestTape (bif active d P then P else
      (⟨PosetCode.empty,PosetCode.isPoset_empty⟩ : Poset)) (ceiling (guess P.code))) else
      Slices.adaptiveReport K d (selectInput P [])) = _
  cases active d P <;> rfl

theorem guarded_spec (K d : ℕ) (P : Poset) :
    let s := guarded K d P
    verdict P s = (true,true) ∧ s.1 = jumpResult P ∧
      s.2.1 = guess P.code ∧ s.2.2.1 ≤ (Slices.adaptive K d P).2.2.1 := by
  obtain ⟨v,j,g,_⟩ := Slices.adaptive_spec K d P
  rw [guarded_eq]
  cases active d P with
  | false => exact ⟨v,j,g,le_rfl⟩
  | true =>
    obtain ⟨ok,_,_,eq,_⟩ := automaticJoint_spec P
    rw [verdict_eq] at v
    have pass : solutionBit P (Slices.adaptive K d P) = true := (Prod.mk.inj v).1
    exact ⟨ok,rfl,rfl,eq.le.trans (solutionBit_bounds P pass).2.2⟩

theorem preserves_exact (K d : ℕ) (P : Poset)
    (h : (Slices.adaptive K d P).2.2.1 = treewidth (HasseAdj P.code.rel)) :
    (guarded K d P).2.2.1 = treewidth (HasseAdj P.code.rel) := by
  rw [guarded_eq]
  cases active d P
  · exact h
  · exact (automaticJoint_spec P).2.2.2.1

end HasseJump.Frontier.Exact.District
