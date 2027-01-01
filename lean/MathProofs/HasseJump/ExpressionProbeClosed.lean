import MathProofs.HasseJump.ExpressionProbeExchange
import MathProofs.HasseJump.ExpressionProbeRankCertificate

/-! # A closed search layer certifies a minimum terminal cut

On the required and reached vertices the selected vectors span both
tags. Every other available vertex has a selected tag, since otherwise
it would have been a source. Adding the two counts yields the certificate.
-/

namespace HasseJump.Clique.Search.Probe
open Finset

section

variable {V : Type} [DecidableEq V] {G : V → V → Prop} [DecidableRel G]
  {W U : Finset V} {B : Finset (V × Bool)} {j : ℕ}

private theorem retained : layer G W U B 0 ⊆ layer G W U B j := by
  induction j with
  | zero => exact fun _ m => m
  | succ j ih => exact fun _ m => layer_mono (ih m)

private theorem outside_count :
    (U \ (W ∪ layer G W U B j)).card ≤
      (B \ (B ∩ owners (W ∪ layer G W U B j))).card := by
  apply card_le_card_of_surjOn Prod.fst
  intro x hx
  obtain ⟨avail,out⟩ := mem_sdiff.mp hx
  have selected : ∃ p ∈ B, p.1 = x := by
    by_contra missing
    have src : x ∈ layer G W U B 0 := source_iff.mpr
      ⟨mem_sdiff.mpr ⟨avail,fun m => out (mem_union.mpr (.inl m))⟩,
        fun p hp e => missing ⟨p,hp,e⟩⟩
    exact out (mem_union.mpr (.inr (retained src)))
  obtain ⟨p,hp,rfl⟩ := selected
  refine ⟨p,mem_sdiff.mpr ⟨hp,?_⟩,rfl⟩
  exact fun m => out (mem_product.mp (mem_inter.mp m).2).1

private theorem closed_span (h : Matching G W U B)
    (stop : layer G W U B (j+1) = layer G W U B j)
    (fail : Blocked G (layer G W U B j) B) :
    ∀ p ∈ owners (W ∪ layer G W U B j),
      Spanned G (B ∩ owners (W ∪ layer G W U B j)) p := by
  intro p hp
  rcases mem_union.mp (mem_product.mp hp).1 with fixed | reached
  · have sub : B ∩ owners W ⊆ B ∩ owners (W ∪ layer G W U B j) := by
      intro q hq
      obtain ⟨chosen,m⟩ := mem_inter.mp hq
      exact mem_inter.mpr ⟨chosen,mem_product.mpr
        ⟨mem_union.mpr (.inl (mem_product.mp m).1),mem_univ _⟩⟩
    have fixedSpan := h.fixed p (mem_product.mpr ⟨fixed,mem_univ _⟩)
    exact fixedSpan.trans fun _ m => spanned_mem (sub m)
  · have hit : p ∈ owners (layer G W U B j) := mem_product.mpr ⟨reached,mem_univ _⟩
    refine h.ind.restrict (fail p hit) inter_subset_left ?_
    intro q hq absent
    have out : q.1 ∉ W ∪ layer G W U B j :=
      fun m => absent (mem_inter.mpr ⟨hq,mem_product.mpr ⟨m,mem_univ _⟩⟩)
    by_contra lost
    have next : q.1 ∈ layer G W U B (j+1) := step_iff.mpr (.inr
      ⟨mem_sdiff.mpr ⟨h.inside q hq,fun m => out (mem_union.mpr (.inl m))⟩,
        p,hit,q,hq,rfl,lost⟩)
    rw [stop] at next
    exact out (mem_union.mpr (.inr next))

end

theorem Matching.closed {V : Type} [DecidableEq V] [Fintype V]
    {G : V → V → Prop} [DecidableRel G] {W T : Finset V} {B : Finset (V × Bool)} {j : ℕ}
    (h : Matching G W (univ \ (T \ W)) B) (sub : W ⊆ T)
    (stop : layer G W (univ \ (T \ W)) B (j+1) = layer G W (univ \ (T \ W)) B j)
    (fail : Blocked G (layer G W (univ \ (T \ W)) B j) B) :
    RankCertificate G T W (W ∪ layer G W (univ \ (T \ W)) B j) ∧
    (univ \ (T \ W)).card + cutRank G (W ∪ layer G W (univ \ (T \ W)) B j) ≤ B.card := by
  let U := univ \ (T \ W)
  let S := W ∪ layer G W U B j
  have avail : S ⊆ U := by
    intro x hx
    rcases mem_union.mp hx with hw | hl
    · exact mem_sdiff.mpr ⟨mem_univ _,fun m => (mem_sdiff.mp m).2 hw⟩
    · exact (mem_sdiff.mp (layer_sub hl)).1
  have split : T ∩ S = W := by
    ext x
    constructor
    · intro hx
      obtain ⟨xt,xs⟩ := mem_inter.mp hx
      by_contra nw
      exact (mem_sdiff.mp (avail xs)).2 (mem_sdiff.mpr ⟨xt,nw⟩)
    · exact fun hw => mem_inter.mpr ⟨sub hw,mem_union.mpr (.inl hw)⟩
  have rank : poolRank G (owners S) ≤ (B ∩ owners S).card :=
    pool_le (closed_span h stop fail)
  rw [pool_full] at rank
  have rest : (U \ S).card ≤ (B \ (B ∩ owners S)).card :=
    outside_count (G := G) (U := U) (W := W) (B := B) (j := j)
  have sides := card_sdiff_add_card_eq_card avail
  have tags := card_sdiff_add_card_eq_card (show B ∩ owners S ⊆ B from inter_subset_left)
  have size : U.card + cutRank G S ≤ B.card := by omega
  exact ⟨⟨split,B,h.inside,h.unique,h.ind,size⟩,size⟩

end HasseJump.Clique.Search.Probe
