import MathProofs.HasseJump.ExpressionProbeNames

/-! # How many independent representatives can be selected? -/

namespace HasseJump.Clique.Search.Probe.Table
open HasseTreedepth Param Finset
open Profiles (target)

noncomputable def capacity (p : Poset) (T W : Finset (Fin p.code.N)) :=
  (allowed T W).card + cutRank (target false p) (solve (target false p) T W)

variable {p : Poset} {T W : Finset (Fin p.code.N)} {B : Finset (Fin p.code.N × Bool)}

theorem capacity_le (p : Poset) {T W : Finset (Fin p.code.N)} (sub : W ⊆ T) :
    capacity p T W ≤ p.code.N := by
  obtain ⟨_,C,_,_,ind,large⟩ := solve_spec (G := target false p) sub
  have small := ind.fintype_card_le_finrank
  rw [Fintype.card_coe,Module.finrank_pi,Fintype.card_fin] at small
  exact large.trans small

/-- Split any matching at a minimizing side. The inside tags are
independent in its pool. The others have distinct exterior owners. -/
theorem matching_le (sub : W ⊆ T) (h : Matching (target false p) W (allowed T W) B) :
    B.card ≤ capacity p T W := by
  let A := solve (target false p) T W
  have split : T ∩ A = W := (solve_spec (G := target false p) sub).1
  have wa : W ⊆ A := by rw [← split]; exact inter_subset_right
  have au : A ⊆ allowed T W := by
    intro x m
    exact mem_sdiff.mpr ⟨mem_univ _,fun bad => (mem_sdiff.mp bad).2
      (split ▸ mem_inter.mpr ⟨(mem_sdiff.mp bad).1,m⟩)⟩
  let C := B ∩ owners A
  let D := B \ C
  have small : C ⊆ B := inter_subset_left
  have inner : C.card ≤ A.card + cutRank (target false p) A :=
    independent_bound _ A C (fun _ m => (mem_product.mp (mem_inter.mp m).2).1) (h.ind.sub small)
  have outside (t) (m : t ∈ D) : t.1 ∉ A := fun a =>
    (mem_sdiff.mp m).2 (mem_inter.mpr ⟨(mem_sdiff.mp m).1,mem_product.mpr ⟨a,mem_univ _⟩⟩)
  have inj : Set.InjOn Prod.fst (D : Set (Fin p.code.N × Bool)) := by
    intro t ht u hu eq
    exact h.unique t (mem_sdiff.mp ht).1 u (mem_sdiff.mp hu).1 (fun w => outside t ht (wa w)) eq
  have incl : D.image Prod.fst ⊆ allowed T W \ A := by
    intro x hx
    obtain ⟨t,m,rfl⟩ := mem_image.mp hx
    exact mem_sdiff.mpr ⟨h.inside t (mem_sdiff.mp m).1,outside t m⟩
  have outer := card_le_card incl
  rw [card_image_of_injOn inj] at outer
  have tags : D.card + C.card = B.card := card_sdiff_add_card_eq_card small
  have sides := card_sdiff_add_card_eq_card au
  change B.card ≤ (allowed T W).card + cutRank (target false p) A
  omega

end HasseJump.Clique.Search.Probe.Table
