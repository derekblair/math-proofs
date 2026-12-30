import MathProofs.HasseJump.ExpressionLocalDirectory

/-! # Comparing explicit directories on the same orders

Every affordable saturated directory gives an affordable binary one.
The converse fails even at width three on a connected order.
-/

namespace HasseJump.Clique.Search.LocalSupports
open HasseTreedepth Param Frontier.Exact.Blocks
open Parts (part name ByPalette)
open Saturated.Pentagon (tail less whole rel)
open Saturated.Local (peak work_bound)

variable (d : Bool)

theorem old_bound (p : Poset) : 2^residual d p ≤ peak d p + 1 := by
  by_cases h : p.code.N = 0
  · rw [residual,h,List.range_zero,List.map_nil]
    exact Nat.succ_le_succ (Nat.zero_le _)
  have ne : ((List.range p.code.N).map fun i => (Saturated.Local.request d (part p i)).code.N) ≠
      [] := by
    intro eq
    have e := congrArg List.length eq
    rw [List.length_map,List.length_range,List.length_nil] at e
    exact h e
  have m : Saturated.Local.residual d p ∈
      (List.range p.code.N).map fun i => (Saturated.Local.request d (part p i)).code.N :=
    maxList_mem ne
  obtain ⟨i,hi,e⟩ := List.mem_map.mp m
  let q := Saturated.Local.request d (part p i)
  have base : 2 ≤ Profiles.width d q + 1 := Nat.succ_le_succ (Parts.width_pos q d)
  have size : residual d p ≤ q.code.N := (residual_le d p).trans_eq e.symm
  exact Nat.le_succ_of_le (((Nat.pow_le_pow_right (by decide : 0 < 2) size).trans
    (Nat.pow_le_pow_left base _)).trans (work_bound d p (List.mem_range.mp hi)))

theorem of_saturated (M : CostModel) {A : Poset → Prop}
    (h : Saturated.Local.Writer treeModel d A) : Writer d M A :=
  of_power d M ((Saturated.Local.peak_of_writer h).poly
    ((PolyIn.self.add (PolyIn.const 1)).mono (old_bound d)))

theorem tail_zero (j : ℕ) : residual d (tail j) = 0 := by
  let p := tail j
  let z : Fin (j+5) := ⟨0,by omega⟩
  have all (x : Fin (j+5)) : label p x.val = label p z.val := by
    by_cases h : x.val = 0
    · rw [h] <;> rfl
    have e : p.code.rel z x := (rel j z x).mpr (by change less 0 x.val; unfold less; omega)
    exact (Parts.label_rel p e).symm
  obtain ⟨i,_,eq⟩ := whole j
  have idx : i = label p z.val := by
    have pos : 0 < (part p i).code.N := by
      change 0 < (part (tail j) i).code.N
      rw [eq]
      exact (show 0 < j+5 by omega)
    let x : Fin (part p i).code.N := ⟨0,pos⟩
    exact (Parts.name_label p i x).symm.trans (all (name p i x))
  apply Nat.eq_zero_of_le_zero
  apply maxList_le
  intro v hv
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hv
  by_cases h : r = i
  · rw [h,eq,request,tail_ready,Bool.cond_true]
    exact le_rfl
  have size : (part p r).code.N ≤ 0 := by
    by_contra lack
    let x : Fin (part p r).code.N := ⟨0,Nat.lt_of_not_ge lack⟩
    exact h (((Parts.name_label p r x).symm.trans (all (name p r x))).trans idx.symm)
  exact (request_size d _).trans ((Saturated.Local.request_size d _).trans size)

theorem strict :
    Writer d treeModel Exterior.Tails ∧ ¬ Saturated.Local.Writer treeModel d Exterior.Tails := by
  refine ⟨of_power d _ ⟨fun _ => 1,0,?_⟩,Saturated.Pentagon.obstruction d⟩
  rintro _ ⟨j,rfl⟩
  dsimp only
  rw [tail_zero,pow_zero,pow_zero,mul_one]

end HasseJump.Clique.Search.LocalSupports
