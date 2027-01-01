import MathProofs.HasseJump.BagAtomRange

/-! # The full bank at the first feasible cutoff

The panel squares the length of the concatenated list. This
absorbs the difference between the word base and the time bound.
-/

namespace HasseJump.Frontier.Exact.Atoms
open HasseTreedepth Param Transfer.Traversal
open Slices (ceiling rows entries)
open District (words panel)

def finalTable (P : Poset) :=
  let K := scan P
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

theorem final_wide (P : Poset) : demand P ≤ (finalTable P).length := by
  let L := scan P
  obtain ⟨s,ms,eq⟩ := attaining P L
  let block := fun i => words (i :: members P L s) (L+1)
  have lower : (block 0).length ≤ (options P L).length := by
    have step : (block 0).length ≤ ((List.range (P.code.N+1)).flatMap block).length := by
      conv_rhs => rw [List.length_flatMap]
      exact sum_ge (List.mem_map.mpr ⟨0,List.mem_range.mpr (Nat.succ_pos _),rfl⟩)
    conv_rhs => rw [options,List.length_flatMap]
    exact step.trans (sum_ge (List.mem_map.mpr ⟨s,ms,rfl⟩))
  have room : (largest P L+1)^(L+1) ≤ (options P L).length := by
    refine le_trans ?_ lower
    unfold block
    rw [words,List.length_map,List.length_cons,eq]
    exact rows_lower _ _
  have width : L ≤ largest P L := by
    unfold L
    rw [scan_eq]
    exact width_population P
  have eqD : demand P = (largest P L+2)^(L+1) := by
    unfold demand allowance L
    rw [scan_eq]
  change demand P ≤ (table P L (least P L) (P.code.N+1)).length
  rw [table_length,keys,panel_length,eqD]
  have two : 2 ≤ (options P L).length := by
    have first : 2 ≤ (block 0).length := by
      have many : 1 ≤ (members P L s).length+1 := Nat.succ_pos _
      unfold block
      rw [words,List.length_map,List.length_cons,rows,List.length_cons,List.length_flatMap]
      simp only [List.length_map,sum_map_const,List.length_range]
      have pos : 0 < (rows ((members P L s).length+1) L).length :=
        lt_of_lt_of_le (Nat.pow_pos many) (rows_lower _ _)
      exact Nat.succ_le_succ (Nat.mul_pos many pos)
    exact first.trans lower
  have enough := Nat.le_mul_of_pos_right (options P L).length
    (Nat.mul_pos (Nat.succ_pos P.code.N) (Nat.succ_pos P.code.N))
  by_cases small : largest P L = 0
  · have zero : L = 0 := by omega
    conv_lhs => rw [small,zero,pow_one]
    exact two.trans (Nat.le_mul_of_pos_right _
      (lt_of_lt_of_le (by decide : 0 < 2) (two.trans enough)))
  have square : largest P L+2 ≤ (largest P L+1)*(largest P L+1) := by
    have := Nat.mul_le_mul_left (largest P L+1) (by omega : 2 ≤ largest P L+1)
    omega
  refine (Nat.pow_le_pow_left square _).trans ?_
  rw [mul_pow]
  exact Nat.mul_le_mul room (room.trans enough)

private theorem run_at (M : CostModel) :
    ∃ time, M.Runs (fun q : Poset × ℕ =>
      table q.1 q.2 (least q.1 q.2) (q.1.code.N+1)) time ∧
      PolyIn time (fun q => (largest q.1 q.2+2)^(q.2+1) + csize q) := by
  let B := fun q : Poset × ℕ => largest q.1 q.2+2
  let E := fun q : Poset × ℕ => q.2+1
  have b : PTS M B := (pts_largest PTS.fst PTS.snd).add (PTS.const 2)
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
  with_scan (run_at M)

end HasseJump.Frontier.Exact.Atoms
