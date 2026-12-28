import MathProofs.HasseJump.ExpressionSaturateForest

/-! # When the component shortcut fires

Spread at most one on representatives already implies the forest test.
Thus the decision to skip is the same in both readings.
-/

namespace HasseJump.Clique.Search.Saturated.Local
open HasseTreedepth Param Finset
open Profiles (quotient width)
open Parts (part)

variable (p : Poset)

theorem narrow (h : Band.spread p ≤ 1) : Woods.passes p = true := by
  have close (x y : Fin p.code.N) (a : HasseAdj p.code.rel x y) :
      x.val ≤ y.val+1 ∧ y.val ≤ x.val+1 := by
    rcases a with e | e
    · exact (Band.spread_le_iff p 1).mp h x y e
    · exact ((Band.spread_le_iff p 1).mp h y x e).symm
  have : IsStrictOrder _ p.code.rel := p.isPoset
  apply (Woods.passes_iff p).mpr
  intro s hs _
  let x := s.min' hs
  have next (y) (m : y ∈ s) (a : HasseAdj p.code.rel x y) : y.val = x.val+1 := by
    have b : x.val ≤ y.val := s.min'_le _ m
    have c := close x y a
    have ne : x.val ≠ y.val := by
      intro eq
      have e : x = y := Fin.ext eq
      rw [← e] at a
      exact irrefl_of p.code.rel x (a.elim (fun l => l.1) (fun r => r.1))
    omega
  exact ⟨x,s.min'_mem hs,fun y hy z hz a b => Fin.ext ((next y hy a).trans (next z hz b).symm)⟩

theorem ready_eq (d : Bool) : Woods.ready d p = (Two.test 4 0 p || Woods.eligible p) := by
  rw [Woods.ready,Two.palette_eq]
  cases Two.test 4 0 p with
  | true => rfl
  | false =>
    by_cases h : Band.palette p ≤ 3
    · have e : Woods.eligible p = true :=
        narrow (quotient p) (by change Band.band p ≤ 1; unfold Band.palette at h; omega)
      simp [e]
    · simp [h]

theorem same_residual : residual true p = residual false p := by
  simp only [residual,request,ready_eq]

theorem bounds : peak false p ≤ peak true p ∧ peak true p ≤ (peak false p)^3 := by
  have order (q : Poset) :
      work false q ≤ work true q ∧ work true q ≤ (work false q)^3 := by
    rw [work_eq,work_eq,ready_eq,ready_eq]
    cases (Two.test 4 0 q || Woods.eligible q) with
    | true => exact ⟨le_rfl,by simp⟩
    | false =>
      obtain ⟨lo,hi⟩ := width_comparison q
      change (coverWidth q+1)^(quotient q).code.N ≤ (directedWidth q+1)^(quotient q).code.N ∧
        (directedWidth q+1)^(quotient q).code.N ≤ ((coverWidth q+1)^(quotient q).code.N)^3
      refine ⟨Nat.pow_le_pow_left (Nat.succ_le_succ lo) _,?_⟩
      rw [← pow_mul,Nat.mul_comm _ 3,pow_mul]
      apply Nat.pow_le_pow_left
      have pos : 0 < coverWidth q := Parts.width_pos q false
      have a := Nat.mul_le_mul_left (coverWidth q) (show 1 ≤ coverWidth q from pos)
      have b := Nat.zero_le (coverWidth q ^ 3)
      nlinarith
  constructor
  · apply maxList_le
    intro v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    exact (order _).1.trans (work_bound true p (List.mem_range.mp hi))
  · apply maxList_le
    intro v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    exact (order _).2.trans (Nat.pow_le_pow_left (work_bound false p (List.mem_range.mp hi)) _)

end HasseJump.Clique.Search.Saturated.Local
