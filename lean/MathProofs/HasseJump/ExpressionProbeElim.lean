import MathProofs.HasseJump.Correct
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # One column of binary elimination

Use the first generator with a set bit in the current column. Subtract
its multiple from every generator and from the query row. An empty
pivot list supplies the zero vector. The number of rows never changes.
-/

namespace HasseJump.Clique.Search.Probe.Elim

abbrev Sheet := List (List Bool) × List Bool

def vector (n : ℕ) (row : List Bool) (x : Fin n) : ZMod 2 :=
  if row.getD x.val false = true then 1 else 0

def pivot (rows : List (List Bool)) (i : ℕ) :=
  (rows.filter fun r => r.getD i false).getD 0 []

def clearRow (n i : ℕ) (p r : List Bool) :=
  (List.range n).map fun j =>
    bif r.getD i false && p.getD j false then !(r.getD j false) else r.getD j false

def step (n : ℕ) (s : Sheet) (i : ℕ) : Sheet :=
  let f := clearRow n i (pivot s.1 i)
  (s.1.map f, f s.2)

noncomputable abbrev hull (n : ℕ) (rows : List (List Bool)) :=
  Submodule.span (ZMod 2) (vector n '' {v | v ∈ rows})

def Inside (n : ℕ) (s : Sheet) := vector n s.2 ∈ hull n s.1

theorem pivot_spec (rows : List (List Bool)) (i : ℕ) :
    (pivot rows i ∈ rows ∧ (pivot rows i).getD i false = true) ∨
    (pivot rows i = [] ∧ ∀ r ∈ rows, r.getD i false = false) := by
  unfold pivot
  cases h : rows.filter (fun r => r.getD i false) with
  | nil =>
    refine .inr ⟨rfl,fun r hr => Bool.eq_false_iff.mpr fun bit => ?_⟩
    have m : r ∈ rows.filter (fun a => a.getD i false) := List.mem_filter.mpr ⟨hr,bit⟩
    rw [h] at m
    exact List.not_mem_nil m
  | cons r tail =>
    have m : r ∈ rows.filter (fun a => a.getD i false) := by
      rw [h]
      exact List.mem_cons_self
    rw [List.getD_cons_zero]
    exact .inl (List.mem_filter.mp m)

variable {n : ℕ}

private theorem bit_sub (a b c : Bool) :
    (if (bif b && c then !a else a) = true then (1 : ZMod 2) else 0) =
      (if a = true then 1 else 0) - (if b = true then 1 else 0) *
        (if c = true then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> decide

theorem vector_clear (i : Fin n) (p r : List Bool) :
    vector n (clearRow n i.val p r) = vector n r - vector n r i • vector n p := by
  funext j
  have hj : j.val < (List.range n).length := by rw [List.length_range]; exact j.isLt
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  unfold vector clearRow
  rw [getD_map _ _ hj,List.getElem_range]
  exact bit_sub (r.getD j.val false) (r.getD i.val false) (p.getD j.val false)

theorem pivot_mem (n : ℕ) (rows : List (List Bool)) (i : ℕ) :
    vector n (pivot rows i) ∈ hull n rows := by
  rcases pivot_spec rows i with ⟨m,_⟩ | ⟨e,_⟩
  · exact Submodule.subset_span ⟨pivot rows i,m,rfl⟩
  · have z : vector n [] = 0 := by funext x; simp [vector]
    rw [e,z]
    exact (hull n rows).zero_mem

theorem step_le (s : Sheet) (i : Fin n) :
    hull n (step n s i.val).1 ≤ hull n s.1 := by
  apply Submodule.span_le.mpr
  rintro _ ⟨r,m,rfl⟩
  change r ∈ s.1.map (clearRow n i.val (pivot s.1 i.val)) at m
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp m
  rw [vector_clear i]
  exact (hull n s.1).sub_mem (Submodule.subset_span ⟨u,hu,rfl⟩)
    ((hull n s.1).smul_mem _ (pivot_mem n s.1 i.val))

theorem step_iff (s : Sheet) (i : Fin n) :
    Inside n (step n s i.val) ↔ Inside n s := by
  let p := pivot s.1 i.val
  let T := hull n (step n s i.val).1
  change vector n (clearRow n i.val p s.2) ∈ T ↔ vector n s.2 ∈ hull n s.1
  rw [vector_clear i]
  constructor
  · intro h
    have back := (hull n s.1).add_mem (step_le s i h)
      ((hull n s.1).smul_mem (vector n s.2 i) (pivot_mem n s.1 i.val))
    simpa only [p,sub_add_cancel] using back
  · intro h
    refine Submodule.span_induction
      (p := fun (v : Fin n → ZMod 2) _ => v - v i • vector n p ∈ T) ?_ ?_ ?_ ?_ h
    · rintro _ ⟨r,m,rfl⟩
      rw [← vector_clear i]
      have a : clearRow n i.val p r ∈ (step n s i.val).1 :=
        List.mem_map.mpr ⟨r,m,rfl⟩
      exact Submodule.subset_span ⟨clearRow n i.val p r,a,rfl⟩
    · simpa only [Pi.zero_apply,zero_smul,sub_zero] using T.zero_mem
    · intro u v _ _ hu hv
      rw [Pi.add_apply,add_smul,← sub_add_sub_comm]
      exact T.add_mem hu hv
    · intro c u _ hu
      rw [Pi.smul_apply,smul_eq_mul,mul_smul,← smul_sub]
      exact T.smul_mem c hu

end HasseJump.Clique.Search.Probe.Elim
