import MathProofs.HasseJump.BagPairsTime

/-! # A lower bound on writing the full list

Even if every component alphabet is empty there is a nominal extra
letter in each panel. The cost counts repetitions of equal keys.
-/

namespace HasseJump.Frontier.Exact.Pairs
open HasseTreedepth Param Transfer.Traversal
open Slices (ceiling rows entries)
open District (words panel)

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

private theorem attaining (P : Poset) (L : ℕ) :
    ∃ i ≤ P.code.N, (members P L i).length = largest P L := by
  by_cases h : P.code.N = 0
  · have zero : largest P L = 0 := by simp [largest,h,maxList]
    exact ⟨0,Nat.zero_le _,le_antisymm (le_largest P L 0) (by rw [zero]; exact Nat.zero_le _)⟩
  have ne : ((List.range P.code.N).map fun i => (members P L i).length) ≠ [] := by
    intro e
    have len := congrArg List.length e
    simp only [List.length_map,List.length_range,List.length_nil] at len
    exact h len
  obtain ⟨i,mi,eq⟩ := List.mem_map.mp (maxList_mem ne)
  exact ⟨i,(List.mem_range.mp mi).le,eq⟩

theorem final_wide (P : Poset) : demand P ≤ (finalTable P).length := by
  let L := ceiling (guess P.code)
  have hi : treewidth (HasseAdj P.code.rel) ≤ L :=
    (decompose_bounds P).2.1.trans (decompose_bounds P).2.2.1
  obtain ⟨g,hg,eq⟩ := attaining P L
  let block := fun a => panel P (words (a :: members P L g) (L+1))
  let bs := words (0 :: members P L g) (L+1)
  have lower : (panel P bs).length ≤ (finalTable P).length := by
    change _ ≤ (table P L (least P L) (P.code.N+1)).length
    conv_rhs => rw [table_length,keys,List.length_flatMap]
    have step : (panel P bs).length ≤ ((List.range (P.code.N+1)).flatMap block).length := by
      conv_rhs => rw [List.length_flatMap]
      exact sum_ge (List.mem_map.mpr ⟨0,List.mem_range.mpr (Nat.succ_pos _),rfl⟩)
    exact step.trans (sum_ge (List.mem_map.mpr
      ⟨g,List.mem_range.mpr (Nat.lt_succ_of_le hg),rfl⟩))
  have room : demand P ≤ bs.length := by
    unfold bs
    rw [words,List.length_map,List.length_cons,eq]
    exact (Nat.pow_le_pow_left (Nat.succ_le_succ (cover_le_largest P L hi)) _).trans
      ((Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.succ_le_succ hi)).trans (rows_lower _ _))
  have pos : 0 < bs.length := lt_of_lt_of_le (Nat.pow_pos (Nat.succ_pos _)) room
  rw [panel_length] at lower
  exact room.trans ((Nat.le_mul_of_pos_right _
    (Nat.mul_pos pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))).trans lower)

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
  with_guess (run_at M)

end HasseJump.Frontier.Exact.Pairs
