import MathProofs.DyadicRank.Discovery
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Row IDs selected from the input, with a rank-sized nonsingular minor.
The elimination lemma applies both over the rationals and over prime fields. -/
noncomputable section
namespace DyadicRank.Pivot
open Matrix Finset

variable {I J K : Type} [Field K]

def rows (A : Matrix I J K) (s : Finset I) := A.submatrix (fun i : s => i.val) id

def space (A : Matrix I J K) := Submodule.span K (Set.range A.row)

theorem row_mem (A : Matrix I J K) (s : Finset I) {i : I} (hi : i ∈ s) :
    A.row i ∈ space (rows A s) := Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩

theorem space_le (A : Matrix I J K) (s : Finset I) :
    space (rows A s) ≤ space A := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact Submodule.subset_span ⟨i.val, rfl⟩

variable [DecidableEq I] [DecidableEq K]

def scan (cs : List J) : List I → Matrix I J K → Finset I
  | [], _ => ∅
  | i :: is, A =>
    match cs.find? (fun j => decide (A i j ≠ 0)) with
    | none => scan cs is A
    | some j => insert i (scan cs is (residual A i j))

variable [Fintype I] [Fintype J]

private theorem scan_spec (cs : List J) (hc : ∀ j, j ∈ cs) (rs : List I) (A : Matrix I J K)
    (hz : ∀ i, i ∉ rs → ∀ j, A i j = 0) :
    (scan cs rs A).card ≤ A.rank ∧ space A ≤ space (rows A (scan cs rs A)) := by
  induction rs generalizing A with
  | nil =>
    have he : A = 0 := by ext i j; exact hz i (by simp) j
    constructor
    · simp [scan]
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      rw [show A.row i = 0 by subst A; rfl]
      exact Submodule.zero_mem _
  | cons i is ih =>
    rw [scan]
    split
    next h =>
      apply ih
      intro k hk j
      by_cases he : k = i
      · subst k
        simpa using List.find?_eq_none.mp h j (hc j)
      · exact hz k (by simp [he,hk]) j
    next j h =>
      have hp : A i j ≠ 0 := by simpa using List.find?_some h
      let B := residual A i j
      have ht : ∀ k, k ∉ is → ∀ l, B k l = 0 := by
        intro k hk l
        by_cases he : k = i
        · subst k
          exact pivot_zero hp _
        · have h₀ := hz k (by simp [he, hk])
          simp [B, residual, h₀]
      obtain ⟨hr, hd⟩ := ih B ht
      let t := scan cs is B
      have e (k : I) : B.row k = A.row k - (A k j / A i j) • A.row i := by
        funext l
        change A k l - A k j * (A i l / A i j) = A k l - A k j / A i j * A i l
        ring
      constructor
      · exact (card_insert_le _ _).trans ((Nat.succ_le_succ hr).trans (residual_rank_lt A hp))
      · let S := space (rows A (insert i t))
        have hi : A.row i ∈ S := row_mem A _ (mem_insert_self _ _)
        have hb : space (rows B t) ≤ S := by
          apply Submodule.span_le.mpr
          rintro _ ⟨k, rfl⟩
          change B.row k.val ∈ S
          rw [e]
          exact S.sub_mem (row_mem A _ (mem_insert_of_mem k.property)) (S.smul_mem _ hi)
        apply Submodule.span_le.mpr
        rintro _ ⟨k, rfl⟩
        have hm : B.row k ∈ S := hb (hd (Submodule.subset_span ⟨k, rfl⟩))
        rw [e] at hm
        exact (S.sub_mem_iff_left (S.smul_mem (A k j / A i j) hi)).mp hm

def selectRows (A : Matrix I J K) := scan univ.toList univ.toList A

theorem selected (A : Matrix I J K) :
    (selectRows A).card = A.rank ∧ (rows A (selectRows A)).rank = A.rank := by
  obtain ⟨hc,hs⟩ := scan_spec univ.toList (by simp) univ.toList A (by simp)
  have he : space A = space (rows A (selectRows A)) := le_antisymm hs (space_le _ _)
  have hr : (rows A (selectRows A)).rank = A.rank := by
    rw [rank_eq_finrank_span_row, rank_eq_finrank_span_row]
    exact congrArg (fun Z : Submodule K (J → K) => Module.finrank K Z) he.symm
  have hu := rank_le_card_height (rows A (selectRows A))
  rw [hr, Fintype.card_coe] at hu
  exact ⟨le_antisymm hc hu, hr⟩

omit [DecidableEq K] in
theorem full_det (H : Matrix I I K) (h : H.rank = Fintype.card I) : H.det ≠ 0 := by
  rw [rank_eq_finrank_span_row] at h
  exact ((Matrix.isUnit_iff_isUnit_det H).mp (Matrix.linearIndependent_row_iff_isUnit.mp
    (linearIndependent_iff_card_eq_finrank_span.mpr h.symm))).ne_zero

/-- The row and column selectors give a nonsingular minor over any field. -/
theorem witness (A : Matrix I J K) :
    ∃ (u : Fin A.rank → I) (v : Fin A.rank → J), (A.submatrix u v).det ≠ 0 := by
  classical
  let B := rows A (selectRows A)
  have hb : B.rank = A.rank := (selected A).2
  let C := rows Bᵀ (selectRows Bᵀ)
  have hc : C.rank = A.rank := (selected Bᵀ).2.trans ((rank_transpose B).trans hb)
  let e := (Fintype.equivFinOfCardEq (show Fintype.card (selectRows A) = A.rank by
    rw [Fintype.card_coe, (selected A).1])).symm
  let f := (Fintype.equivFinOfCardEq (show Fintype.card (selectRows Bᵀ) = A.rank by
    rw [Fintype.card_coe, (selected Bᵀ).1, rank_transpose, hb])).symm
  refine ⟨fun i => (e i).val, fun j => (f j).val, ?_⟩
  change (Cᵀ.submatrix e f).det ≠ 0
  apply full_det
  rw [rank_submatrix, rank_transpose, hc, Fintype.card_fin]

end DyadicRank.Pivot
