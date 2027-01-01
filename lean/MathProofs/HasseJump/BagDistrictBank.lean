import MathProofs.HasseJump.BagDistrictRange

/-! # Output size of the full bank with component alphabets

One group of maximum size suffices for a lower bound. The cases of
zero and one vertex per group can be paid for by the width factor.
-/

namespace HasseJump.Frontier.Exact.District
open HasseTreedepth Param Transfer.Traversal
open Slices (ceiling rows entries)

def finalTable (P : Poset) :=
  let K := ceiling (guess P.code)
  table P K (least P K) (P.code.N+1)

private theorem flat_length {α β : Type} (l : List α) (f : α → List β) (m : ℕ)
    (h : ∀ a, (f a).length = m) : (l.flatMap f).length = l.length * m := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append,h,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

private theorem panel_length (P : Poset) (bs : List (List ℕ)) :
    (panel P bs).length = bs.length * (bs.length * ((P.code.N+1)*(P.code.N+1))) := by
  let ids := List.range (P.code.N+1)
  have len : ids.length = P.code.N+1 := List.length_range
  change (bs.flatMap fun b => bs.flatMap fun h => ids.flatMap fun i =>
    ids.map fun j => entries P b h i j).length =
      bs.length * (bs.length * ((P.code.N+1)*(P.code.N+1)))
  rw [← len]
  apply flat_length
  intro b
  apply flat_length
  intro h
  apply flat_length
  intro i
  exact List.length_map _

private theorem rows_lower (n k : ℕ) : n^k ≤ (rows n k).length := by
  induction k with
  | zero => simp [rows]
  | succ k ih =>
    rw [rows,List.length_cons,List.length_flatMap]
    simp only [List.length_map]
    rw [sum_map_const,List.length_range,pow_succ']
    exact (Nat.mul_le_mul_left n ih).trans (Nat.le_succ _)

private theorem sum_ge {l : List ℕ} {a : ℕ} (m : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => exact (List.not_mem_nil m).elim
  | cons b l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp m with rfl | h
    · exact Nat.le_add_right _ _
    exact (ih h).trans (Nat.le_add_left _ _)

theorem final_wide (P : Poset) :
    demand P ≤ (finalTable P).length + Power.base P := by
  let m := Blocks.largest P
  let K := ceiling (guess P.code)
  let w := treewidth (HasseAdj P.code.rel)
  have hi : w ≤ K := (decompose_bounds P).2.1.trans (decompose_bounds P).2.2.1
  by_cases hm : 2 ≤ m
  · have h : P.code.N ≠ 0 := by
      intro e
      simp [m,Blocks.largest,e,maxList] at hm
    have ne : ((List.range P.code.N).map fun i => (Blocks.members P i).length) ≠ [] := by
      intro e
      have len := congrArg List.length e
      simp only [List.length_map,List.length_range,List.length_nil] at len
      exact h len
    obtain ⟨i,mi,eq⟩ := List.mem_map.mp (maxList_mem ne)
    have hi' := List.mem_range.mp mi
    have sz : (Blocks.members P i).length = m := eq
    let bs := words (Blocks.members P i) (K+1)
    have lower : (panel P bs).length ≤ (finalTable P).length := by
      change _ ≤ (table P K (least P K) (P.code.N+1)).length
      rw [table_length,keys,List.length_flatMap]
      exact sum_ge (List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩)
    refine le_trans ?_ (lower.trans (Nat.le_add_right _ _))
    rw [panel_length]
    have square : m+1 ≤ m*m := by
      have := Nat.mul_le_mul_left m hm
      omega
    have room : m^(K+1) ≤ bs.length := by
      unfold bs
      rw [words,List.length_map,sz]
      exact rows_lower _ _
    calc
      demand P ≤ (m+1)^(K+1) :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.succ_le_succ hi)
      _ ≤ (m*m)^(K+1) := Nat.pow_le_pow_left square _
      _ = m^(K+1) * m^(K+1) := mul_pow _ _ _
      _ ≤ _ := Nat.mul_le_mul room (room.trans
        (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))))
  · have cap : m+1 ≤ w+2 := by omega
    exact (Nat.pow_le_pow_left cap (w+1)).trans (Nat.le_add_left _ _)

private theorem run_at (M : CostModel) :
    ∃ time, M.Runs (fun q : Poset × ℕ =>
      table q.1 q.2 (least q.1 q.2) (q.1.code.N+1)) time ∧
      PolyIn time (fun q => (Blocks.largest q.1+1)^(q.2+1) + csize q) := by
  let B := fun q : Poset × ℕ => Blocks.largest q.1+1
  let E := fun q : Poset × ℕ => q.2+1
  have b : PTS M B := (PTS.fst.comp Blocks.pts_largest).add (PTS.const 1)
  have e : PTS M E := PTS.snd.add (PTS.const 1)
  have v : PTS M fun x : PowerPad B E => x.val := PTS.ident.recode fun _ => rfl
  have power : PolyIn (fun x : PowerPad B E => B x.val.1 ^ E x.val.1) csize :=
    v.snd'.2.mono fun x => x.property.trans (by rw [csize_nat]; exact Nat.le_succ _)
  have k := pts_least v.fst'.fst' v.fst'.snd' power
  exact unpadPower (f := fun q : Poset × ℕ =>
    table q.1 q.2 (least q.1 q.2) (q.1.code.N+1)) b e
    (pts_table v.fst'.fst' v.fst'.snd' k power)

theorem final_time (M : CostModel) :
    ∃ time, M.Runs finalTable time ∧ PolyIn time scale :=
  with_guess (run_at M)

end HasseJump.Frontier.Exact.District
