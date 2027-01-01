import MathProofs.HasseJump.ExpressionProbeExchange

/-! # Equality in the representative bound

At a tight cut the exterior tags cover every available exterior
vertex. The interior tags attain the dimension bound, so no tag
of an interior vertex can extend their independent family.
-/

namespace HasseJump.Clique.Search.Probe
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G : V → V → Prop} [DecidableRel G]
  {W U A : Finset V} {B : Finset (V × Bool)}

theorem Matching.tight (h : Matching G W U B) (wa : W ⊆ A) (au : A ⊆ U)
    (size : U.card + cutRank G A ≤ B.card) :
    (∀ x ∈ U, Missing B x → x ∈ A) ∧
      ∀ p ∈ owners A, Spanned G (B ∩ owners A) p := by
  let C := B ∩ owners A
  let D := B \ C
  have sub : C ⊆ B := inter_subset_left
  have ind : FreeFamily G C := h.ind.sub sub
  have inside (p : V × Bool) (hp : p ∈ C) : p.1 ∈ A := (mem_product.mp (mem_inter.mp hp).2).1
  have inner := independent_bound G A C inside ind
  have outside (p : V × Bool) (hp : p ∈ D) : p.1 ∉ A := by
    obtain ⟨chosen,absent⟩ := mem_sdiff.mp hp
    exact fun m => absent (mem_inter.mpr ⟨chosen,mem_product.mpr ⟨m,mem_univ _⟩⟩)
  have inj : Set.InjOn Prod.fst (D : Set (V × Bool)) := by
    intro p hp q hq eq
    exact h.unique p (mem_sdiff.mp hp).1 q (mem_sdiff.mp hq).1
      (fun hw => outside p hp (wa hw)) eq
  have incl : D.image Prod.fst ⊆ U \ A := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact mem_sdiff.mpr ⟨h.inside p (mem_sdiff.mp hp).1,outside p hp⟩
  have tags : D.card + C.card = B.card := card_sdiff_add_card_eq_card sub
  have sides := card_sdiff_add_card_eq_card au
  have outer := card_le_card incl
  rw [card_image_of_injOn inj] at outer
  have full : D.image Prod.fst = U \ A := by
    apply eq_of_subset_of_card_le incl
    rw [card_image_of_injOn inj]
    omega
  have saturated : C.card = A.card + cutRank G A := by omega
  constructor
  · intro x hx missing
    by_contra out
    have m : x ∈ D.image Prod.fst := by
      rw [full]
      exact mem_sdiff.mpr ⟨hx,out⟩
    obtain ⟨p,hp,e⟩ := mem_image.mp m
    exact missing p (mem_sdiff.mp hp).1 e
  · intro p hp
    change Spanned G C p
    by_contra lost
    have fresh : p ∉ C := fun m => lost (spanned_mem m)
    have allInside (q : V × Bool) (hq : q ∈ insert p C) : q.1 ∈ A := by
      rcases mem_insert.mp hq with rfl | old
      · exact (mem_product.mp hp).1
      · exact inside q old
    have extra := independent_bound G A (insert p C) allInside (ind.insert lost)
    rw [card_insert_of_notMem fresh,saturated] at extra
    omega

end HasseJump.Clique.Search.Probe
