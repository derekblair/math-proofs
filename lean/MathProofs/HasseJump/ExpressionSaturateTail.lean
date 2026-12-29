import MathProofs.HasseJump.ExpressionSaturateBase
import MathProofs.HasseJump.ExpressionSaturateObstruction

/-! # Exponential output already at minimum palette three -/

namespace HasseJump.Clique.Search.Saturated.Pentagon
open HasseTreedepth Param Term
open Profiles (width)

variable {N b : ℕ} {t : Term (Fin N) (Fin 3)}

theorem Segment.step_order (h : Segment b t) (lo : 5 ≤ b) (lt : b < N) :
    ∃ v : Term (Fin N) (Fin 3), Segment (b+1) v ∧
      Coded.leaves (Slots.Syntax.named v) = Coded.leaves (Slots.Syntax.named t) ++ [b] := by
  let z : Fin N := ⟨b,lt⟩
  let u := fork t (leaf z 2)
  have valid : u.Valid := by
    refine ⟨h.valid,trivial,fun x hx m => ?_⟩
    have eq : x = z := Finset.mem_singleton.mp m
    subst x
    exact Nat.lt_irrefl b ((h.mem z).mp hx)
  have mem (x) : x ∈ u.verts ↔ x.val < b+1 := by
    rw [show u = fork t (leaf z 2) from rfl,verts,Finset.mem_union,h.mem,verts,
      Finset.mem_singleton,← Fin.val_inj]
    change x.val < b ∨ x.val = b ↔ _
    omega
  have ink (x) (hx : x ∈ u.verts) :
      u.color x = if x.val = b then 2 else if x.val+1 = b then 1 else 0 := by
    change (fork t (leaf z 2)).color x = _
    rw [color]
    by_cases m : x ∈ t.verts
    · rw [if_pos m,h.ink x m,if_neg ((h.mem x).mp m).ne]
    have a := (mem x).mp hx
    have out := mt (h.mem x).mpr m
    have same : x.val = b := by omega
    rw [if_neg m,if_pos same] <;> rfl
  refine ⟨paint 2 1 (paint 1 0 (link 1 2 u)),⟨⟨valid,by decide⟩,mem,?_,?_,?_⟩,?_⟩
  · intro x hx
    change recode 2 1 (recode 1 0 (u.color x)) = _
    rw [ink x hx]
    by_cases eq : x.val = b
    · rw [if_pos eq,if_pos (show x.val+1 = b+1 by omega)] <;> rfl
    rw [if_neg eq,if_neg (show x.val+1 ≠ b+1 by omega)]
    split <;> rfl
  · intro x hx y hy
    have old : u.edge true x y ↔ x ∈ t.verts ∧ y ∈ t.verts ∧ arc x.val y.val := by
      simp only [u,edge,and_false,or_false]
      exact and_congr_right fun a => and_congr_right fun c => h.graph x a y c
    have last : u.color x = 1 ↔ x.val+1 = b := by
      rw [ink x hx]
      split
      · exact iff_of_false (by decide) (by omega)
      split
      · exact iff_of_true rfl (by assumption)
      · exact iff_of_false (by decide) (by assumption)
    have added : u.color y = 2 ↔ y.val = b := by
      rw [ink y hy]
      split
      · exact iff_of_true rfl (by assumption)
      · exact iff_of_false (by split <;> decide) (by assumption)
    change u.edge true x y ∨ rect true 1 2 (u.color x) (u.color y) ↔ _
    simp only [old,h.mem,rect,last,added,Bool.true_eq_false,false_and,or_false]
    have yb := (mem y).mp hy
    unfold arc
    omega
  · simp only [u,nodes]
    have := h.length
    omega
  · simp [Coded.leaves,Slots.Syntax.named,Slots.Syntax.encode,u,z]

theorem Segment.step (h : Segment b t) (lo : 5 ≤ b) (lt : b < N) :
    ∃ v : Term (Fin N) (Fin 3), Segment (b+1) v := by
  obtain ⟨v,ok,_⟩ := h.step_order lo lt
  exact ⟨v,ok⟩

theorem segment (j : ℕ) (le : j+5 ≤ N) :
    ∃ t : Term (Fin N) (Fin 3), Segment (j+5) t := by
  induction j with
  | zero => exact start le
  | succ j ih =>
    obtain ⟨t,h⟩ := ih (by omega)
    rw [show j.succ+5 = j+5+1 by omega]
    exact h.step (by omega) (by omega)

theorem short (n : ℕ) :
    ∃ t : Term (Fin (n+5)) (Fin 3), t.Presents true (Covers (tail n).code.rel) ∧
      t.nodes = 15+5*n := by
  obtain ⟨t,h⟩ := segment n le_rfl
  have full (x) := (h.mem x).mpr x.isLt
  refine ⟨t,⟨h.valid,full,fun x y =>
    (h.graph x (full x) y (full y)).trans (edge_iff n x y).symm⟩,?_⟩
  have := h.length
  omega

theorem three (n : ℕ) (d : Bool) : width d (tail n) = 3 := by
  obtain ⟨t,a,_⟩ := short n
  have hi := ((directed_spec (tail n)).2.1 3).mp ⟨t,a⟩
  refine Nat.le_antisymm ?_ (Two.lower 4 0 d _ le_rfl (large n))
  cases d
  · exact (width_comparison _).1.trans hi
  · exact hi

end HasseJump.Clique.Search.Saturated.Pentagon
