import MathProofs.HasseJump.ThinPalette
import MathProofs.HasseJump.ThinProjection
import MathProofs.HasseTreedepth.WeftCliqueWide
import Mathlib.Data.Fin.Tuple.Sort

/-! # Enumerating the multiset, leaving the permutation to the solver

With values 0,...,a, the first index above each threshold fits into
one base-(q+1) digit. The spare index q means no value is above it.
Even inconsistent cut vectors decode to legal values.
-/

namespace HasseJump.Thin.Palette
open HasseTreedepth Param

def shade (q a z i : ℕ) :=
  ((List.range a).filter fun t => decide (digit (q+1) z t ≤ i)).length

theorem shade_le (q a z i : ℕ) : shade q a z i ≤ a :=
  (List.length_filter_le _ _).trans_eq List.length_range

variable {q a : ℕ}

private theorem cut_exists (w : Fin q → ℕ) (hw : Monotone w) (t : ℕ) :
    ∃ c < q+1, ∀ i : Fin q, c ≤ i.val ↔ t < w i := by
  classical
  by_cases h : ∃ i : Fin q, t < w i
  · let s := Finset.univ.filter fun i => t < w i
    have ne : s.Nonempty := by
      obtain ⟨i,hi⟩ := h
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    let j := s.min' ne
    have hj : t < w j := (Finset.mem_filter.mp (s.min'_mem ne)).2
    refine ⟨j.val,by omega,fun i => ?_⟩
    exact ⟨fun le => hj.trans_le (hw (show j ≤ i from le)),
      fun hi => s.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)⟩
  · exact ⟨q,Nat.lt_succ_self _,fun i => iff_of_false (Nat.not_le_of_gt i.isLt)
      (fun hi => h ⟨i,hi⟩)⟩

theorem encode_sorted (w : Fin q → ℕ) (hw : Monotone w) (bound : ∀ i, w i ≤ a) :
    ∃ z < (q+1)^a, ∀ i : Fin q, shade q a z i.val = w i := by
  choose c small cut using cut_exists w hw
  refine ⟨numOf (q+1) a c,numOf_lt (Nat.succ_pos q) a c small,fun i => ?_⟩
  rw [shade,← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range),
    List.toFinset_filter,List.toFinset_range]
  have eq : (Finset.range a).filter (fun t =>
      decide (digit (q+1) (numOf (q+1) a c) t ≤ i.val) = true) = Finset.range (w i) := by
    ext t
    rw [Finset.mem_filter,Finset.mem_range,Finset.mem_range,decide_eq_true_eq]
    by_cases ht : t < a
    · rw [digit_numOf (Nat.succ_pos q) a c small ht,cut t i,and_iff_right ht]
    · have := bound i
      omega
  rw [eq,Finset.card_range]

def Possible (q a : ℕ) (T : Tests) :=
  ∃ v : Fin q → ℕ, (∀ i, v i ≤ a) ∧ Accepts T v

def job (q a : ℕ) (T : Tests) (z : ℕ) := query T fun i : Fin q => shade q a z i.val

/-- Exactly (q+1)^a nonadaptive calls suffice. Zero blocks and the
one-value alphabet both give a single call. -/
theorem possible_iff (q a : ℕ) (T : Tests) :
    Possible q a T ↔ ∃ z < (q+1)^a, (job q a T z).answer = true := by
  simp only [job,Grid.answer_true,hits_iff]
  constructor
  · rintro ⟨v,small,ok⟩
    let p := Tuple.sort v
    obtain ⟨z,hz,read⟩ := encode_sorted (fun i => v (p i)) (Tuple.monotone_sort v)
      (fun i => small (p i))
    refine ⟨z,hz,p.symm,?_⟩
    have eq : (fun i : Fin q => shade q a z i.val) ∘ p.symm = v := by
      funext i
      exact (read (p.symm i)).trans (congrArg v (p.apply_symm_apply i))
    rw [eq]
    exact ok
  · rintro ⟨z,_,p,ok⟩
    exact ⟨fun i => shade q a z (p i).val,fun i => shade_le q a z (p i).val,ok⟩

end HasseJump.Thin.Palette
