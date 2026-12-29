import MathProofs.HasseJump.ExpressionProbeRankCertificate
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Dimension of the available unit vectors and adjacency rows

Project the span onto the exterior coordinates. Its image contains
the cut row space and the kernel contains the independent units on
the inside. The earlier bound on independent choices gives the reverse
inequality. No symmetry assumption is needed for this identity.
-/

namespace HasseJump.Clique.Search.Probe
open Finset

variable {V : Type}

def owners (A : Finset V) : Finset (V × Bool) := A ×ˢ univ

variable [DecidableEq V] (G : V → V → Prop) [DecidableRel G]

noncomputable def poolRank (E : Finset (V × Bool)) :=
  Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (pairVector G '' (↑E : Set (V × Bool))))

theorem pool_basis (E : Finset (V × Bool)) :
    ∃ B ⊆ E, LinearIndependent (ZMod 2) (fun p : ↥B => pairVector G p.val) ∧
      B.card = poolRank G E := by
  let v (p : ↥E) := pairVector G p.val
  obtain ⟨I,a,ha,sp,ind⟩ := exists_linearIndependent' (ZMod 2) v
  letI : Fintype I := Fintype.ofInjective a ha
  let f (i) := (a i).val
  let B := univ.image f
  have inj : Function.Injective f := fun _ _ e => ha (Subtype.ext e)
  have rep (p : ↥B) : ∃ i, f i = p.val := by
    obtain ⟨i,_,e⟩ := mem_image.mp p.property
    exact ⟨i,e⟩
  choose g hg using rep
  have one : Function.Injective g := by
    intro p q e
    exact Subtype.ext ((hg p).symm.trans ((congrArg f e).trans (hg q)))
  refine ⟨B,?_,?_,?_⟩
  · intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact (a i).property
  · have eq : (fun p : ↥B => pairVector G p.val) = (v ∘ a) ∘ g :=
      funext fun p => congrArg (pairVector G) (hg p).symm
    rw [eq]
    exact ind.comp g one
  · have size : poolRank G E = Fintype.card I := by
      rw [poolRank,Set.image_eq_range]
      change Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) = _
      rw [← sp,finrank_span_eq_card ind]
    rw [size]
    exact (card_image_of_injective univ inj).trans card_univ

variable [Fintype V]

theorem pool_full (A : Finset V) : poolRank G (owners A) = A.card + cutRank G A := by
  apply le_antisymm
  · obtain ⟨B,sub,ind,size⟩ := pool_basis G (owners A)
    exact size.symm.le.trans (independent_bound G A B (fun _ m => (mem_product.mp (sub m)).1) ind)
  let P := Submodule.span (ZMod 2) (pairVector G '' (↑(owners A) : Set (V × Bool)))
  let q : ↥P →ₗ[ZMod 2] (↥(univ \ A) → ZMod 2) :=
    { toFun := fun v z => v.val z.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have available (x : ↥A) (b : Bool) : pairVector G (x.val,b) ∈ P :=
    Submodule.subset_span ⟨(x.val,b),mem_product.mpr ⟨x.property,mem_univ _⟩,rfl⟩
  have across : cutRank G A ≤ Module.finrank (ZMod 2) (LinearMap.range q) := by
    rw [cutRank,Matrix.rank_eq_finrank_span_row]
    apply Submodule.finrank_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact LinearMap.mem_range.mpr ⟨⟨_,available x true⟩,rfl⟩
  let u (x : ↥A) := pairVector G (x.val,false)
  have li : LinearIndependent (ZMod 2) u := by
    have eq : u = (fun i : V => Pi.single i (1 : ZMod 2)) ∘ Subtype.val := by
      funext i x
      simp [u,pairVector,Pi.single_apply]
    rw [eq]
    exact (Pi.linearIndependent_single_one V (ZMod 2)).comp _ Subtype.val_injective
  have inside (x : ↥A) : (⟨u x,available x false⟩ : ↥P) ∈ LinearMap.ker q := by
    apply LinearMap.mem_ker.mpr
    funext z
    have ne : z.val ≠ x.val := fun e => (mem_sdiff.mp z.property).2 (e.symm ▸ x.property)
    change pairVector G (x.val,false) z.val = 0
    simp [pairVector,ne]
  have units := ((li.codRestrict P (fun x => available x false)).codRestrict
    (LinearMap.ker q) inside).fintype_card_le_finrank
  rw [Fintype.card_coe] at units
  rw [Nat.add_comm]
  exact (Nat.add_le_add across units).trans_eq q.finrank_range_add_finrank_ker

end HasseJump.Clique.Search.Probe
