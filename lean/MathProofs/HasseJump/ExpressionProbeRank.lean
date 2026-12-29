import MathProofs.HasseJump.ExpressionProbeTerminal
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Binary cut rank and the exterior rows

Use a rectangular matrix so its columns are indexed by actual exterior
vertices. A basis chosen from the rows injects into the paired row labels.
Equality of two entries on a spanning family of columns propagates to
the whole column space.
-/

namespace HasseJump.Clique.Search.Probe
open Finset Cuts

variable {V : Type} (G : V → V → Prop) [DecidableRel G]

def crossMatrix (A B : Finset V) : Matrix ↥A ↥B (ZMod 2) :=
  Matrix.of fun (x : ↥A) (y : ↥B) => if G x.val y.val then 1 else 0

theorem entry_iff {A B : Finset V} (x y : ↥A) (z : ↥B) :
    crossMatrix G A B x z = crossMatrix G A B y z ↔ (G x.val z.val ↔ G y.val z.val) := by
  by_cases a : G x.val z.val <;> by_cases b : G y.val z.val <;> simp [crossMatrix,a,b]

theorem column_agreement {I J K : Type} (M : Matrix I J (ZMod 2)) (a : K → J)
    (sp : Submodule.span (ZMod 2) (Set.range (M.col ∘ a)) =
      Submodule.span (ZMod 2) (Set.range M.col))
    (x y : I) (h : ∀ i, M x (a i) = M y (a i)) (z : J) : M x z = M y z := by
  have mem : M.col z ∈ Submodule.span (ZMod 2) (Set.range (M.col ∘ a)) := by
    rw [sp]
    exact Submodule.subset_span ⟨z,rfl⟩
  change M.col z x = M.col z y
  refine Submodule.span_induction (p := fun (v : I → ZMod 2) _ => v x = v y)
    ?_ rfl ?_ ?_ mem
  · rintro _ ⟨i,rfl⟩
    exact h i
  · intro u v _ _ hu hv
    rw [Pi.add_apply,Pi.add_apply,hu,hv]
  · intro c u _ hu
    rw [Pi.smul_apply,Pi.smul_apply,hu]

variable [DecidableEq V] [Fintype V]

noncomputable def cutRank (S : Finset V) := (crossMatrix G S (univ \ S)).rank

theorem rank_le_load (S : Finset V) : cutRank G S ≤ load G S := by
  let M := crossMatrix G S (univ \ S)
  obtain ⟨I,a,ha,sp,ind⟩ := exists_linearIndependent' (ZMod 2) M.row
  letI : Fintype I := Fintype.ofInjective a ha
  let R := S.image (row G S)
  let tag (i : I) : ↥R := ⟨row G S (a i).val,mem_image_of_mem _ (a i).property⟩
  have inj : Function.Injective tag := by
    intro i j e
    have h : row G S (a i).val = row G S (a j).val := congrArg Subtype.val e
    apply ind.injective
    funext z
    exact (entry_iff G (a i) (a j) z).mpr
      ((same G).mp h z.val (mem_sdiff.mp z.property).2).1
  have size : M.rank = Fintype.card I := by
    rw [Matrix.rank_eq_finrank_span_row,← sp,finrank_span_eq_card ind]
  exact size.le.trans ((Fintype.card_le_of_injective tag inj).trans_eq (Fintype.card_coe R))

theorem rank_complement (sym : ∀ x y, G x y → G y x) (S : Finset V) :
    cutRank G (univ \ S) = cutRank G S := by
  have inv : univ \ (univ \ S) = S := by ext; simp
  have flip : crossMatrix G (univ \ S) S = (crossMatrix G S (univ \ S)).transpose := by
    apply Matrix.ext
    intro x y
    have e : G x.val y.val ↔ G y.val x.val := ⟨sym _ _,sym _ _⟩
    simp only [crossMatrix,Matrix.transpose_apply,Matrix.of_apply,e]
  unfold cutRank
  rw [inv,flip,Matrix.rank_transpose]

end HasseJump.Clique.Search.Probe
