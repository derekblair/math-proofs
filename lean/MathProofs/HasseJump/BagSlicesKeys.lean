import MathProofs.HasseJump.BagSlicesRows
import MathProofs.HasseJump.BagTable

/-! # Small keys using the last two boundaries

The old boundary h and the component index i delimit the last
component entered. Index n means there is no restriction. The
current boundary b and threshold j retain a suffix of components.
-/

namespace HasseJump.Frontier.Exact.Slices
open HasseTreedepth Param Finset BagTree

def rows (n : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k+1 => [] :: (List.range n).flatMap fun i => (rows n k).map (List.cons i)

theorem rows_mem (n k : ℕ) (xs : List ℕ)
    (size : xs.length ≤ k) (small : ∀ x ∈ xs, x < n) : xs ∈ rows n k := by
  induction k generalizing xs with
  | zero =>
    have eq := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero size)
    rw [eq,rows]
    exact List.mem_singleton_self _
  | succ k ih =>
    rw [rows]
    cases xs with
    | nil => exact List.mem_cons_self
    | cons x xs =>
      rw [List.length_cons] at size
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨x,List.mem_range.mpr (small x List.mem_cons_self),List.mem_map.mpr
          ⟨xs,ih xs (by omega) (fun y m => small y (List.mem_cons_of_mem _ m)),rfl⟩⟩)

variable (P : Poset)

def select (b h : List ℕ) (i j x : ℕ) :=
  ((!decide (x ∈ b) && !decide (x ∈ h)) &&
    (decide (i = P.code.N) || decide (label P h x = i))) &&
    decide (j ≤ label P b x)

def entries (b h : List ℕ) (i j : ℕ) : Pattern ℕ :=
  ((List.range P.code.N).filter (select P b h i j),b)

def keys (K : ℕ) : List (Pattern ℕ) :=
  let bs := rows P.code.N (K+1)
  let ids := List.range (P.code.N+1)
  bs.flatMap fun b => bs.flatMap fun h => ids.flatMap fun i =>
    ids.map fun j => entries P b h i j

def table (K k j : ℕ) : Bank := (nextBank P k (keys P K))^[j] []

variable (K : ℕ) (S B : Finset (Fin P.code.N))

def Indexed : Prop :=
  ∃ H : Finset (Fin P.code.N), H.card ≤ K+1 ∧ ∃ i ≤ P.code.N, ∃ j ≤ P.code.N,
    ∀ x, x ∈ S ↔ ((x ∉ B ∧ x ∉ H) ∧ (i = P.code.N ∨ tag P H x = i)) ∧ j ≤ tag P B x

theorem indexed_univ : Indexed P K univ ∅ := by
  refine ⟨∅,by simp,P.code.N,le_rfl,0,Nat.zero_le _,?_⟩
  simp

theorem indexed_key (h : Indexed P K S B) (size : B.card ≤ K+1) :
    key S B ∈ keys P K := by
  obtain ⟨H,cap,i,hi,j,hj,eq⟩ := h
  have m (A : Finset (Fin P.code.N)) (a : A.card ≤ K+1) : names P A ∈ rows P.code.N (K+1) := by
    refine rows_mem _ _ _ (by rw [names,List.length_map,row_length]; exact a) ?_
    intro x hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    exact y.isLt
  refine List.mem_flatMap.mpr ⟨names P B,m B size,List.mem_flatMap.mpr
    ⟨names P H,m H cap,List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le hi),
      List.mem_map.mpr ⟨j,List.mem_range.mpr (Nat.lt_succ_of_le hj),?_⟩⟩⟩⟩
  have e : (List.range P.code.N).filter (select P (names P B) (names P H) i j) =
      (row S).map Fin.val := by
    rw [← List.map_coe_finRange_eq_range,List.filter_map,row,listing]
    refine congrArg (List.map Fin.val) (List.filter_congr fun x _ => Bool.eq_iff_iff.mpr ?_)
    simp only [Function.comp_def,select,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
      Bool.eq_false_iff,ne_eq,decide_eq_true_eq,names_mem,eq,tag]
  rw [entries,e] <;> rfl

end HasseJump.Frontier.Exact.Slices
