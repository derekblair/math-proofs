import MathProofs.Erdos151.RamseyCenterDoubles

/-! The two shared marks occur at both centers and at three
doubles. Each row has length at most seven, so their union
falls short of the ten places required by restoration. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x y : Point}


set_option synthInstance.maxSize 2048 in
theorem FourDoubles.no_isolate {X : Point → Finset Point}
    (ok : layerTest 9 6 30 118 134 X L false = true)
    (p : FourDoubles A L) (no : NoPair A L) (floor : 40 ≤ ∑ z, (L z).card)
    (i : x ∈ triples L) (miss : ¬ (neighborsIn A (triples L) x).Nonempty) : False := by
  have big : 2 ≤ (L x).card := by have := mem_triple.mp i; omega
  obtain ⟨a,b,c,f,diff,cover⟩ := p.center_cover no floor big miss
  obtain ⟨out,left,right⟩ := p.sizes ok i c f diff cover
  obtain ⟨d,u,v⟩ := p.shared c f left right
  obtain ⟨m,ad⟩ := mem_filter.mp u
  have bd := (mem_filter.mp v).2
  have two : (L d).card = 2 := (mem_filter.mp m).2
  have pair : L d ⊆ L a ∩ L b := fun _ t => mem_inter.mpr ⟨ad t,bd t⟩
  have sep := p.rows.apart _ _ (p.all_others big miss m
    (by intro eq; rw [← eq,mem_triple.mp i] at two; omega))
  let S := insert b (insert a (under L (L a)))
  have place (z) (j : z ∈ L d) : (row L z).card ≤ 7 ∧ S ⊆ row L z := by
    have sub : row L z ⊆ (univ \ {x}).filter fun w => z ∈ L w := by
      intro w t
      have h : z ∈ L w := (mem_filter.mp t).2
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,?_⟩,h⟩
      intro e
      rw [mem_singleton.mp e] at h
      exact disjoint_left.mp sep h j
    have bound := cell_row_on (S := univ \ {x}) p.rows (mem_triple.mp c.mem)
      (mem_triple.mp f.mem) (fun w t => cover w (fun e => (mem_sdiff.mp t).2 (mem_singleton.mpr e)))
      z (pair j)
    have := card_le_card pair
    have := card_le_card sub
    refine ⟨by omega,?_⟩
    intro w t
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_insert.mp t with rfl|t
    · exact bd j
    rcases mem_insert.mp t with rfl|t
    · exact ad j
    rw [p.same i miss c.mem (fun h => out (mem_union_left _ h)) t u]
    exact j
  have absent (z) (j : z ∈ triples L) : z ∉ under L (L a) := by
    intro h
    have two : (L z).card = 2 := (mem_filter.mp (mem_filter.mp h).1).2
    have := mem_triple.mp j
    omega
  have many : 5 ≤ S.card := by
    have ne : b ≠ a := fun e => diff (by rw [e]; exact self_block _ _)
    have hb : b ∉ insert a (under L (L a)) :=
      fun h => absent b f.mem ((mem_insert.mp h).resolve_left ne)
    unfold S
    rw [card_insert_of_notMem hb,
      card_insert_of_notMem (absent a c.mem)]
    have := p.under_center c left
    omega
  obtain ⟨r,j,s,k,ne⟩ := one_lt_card.mp (show 1 < (L d).card by omega)
  obtain ⟨l,first⟩ := place r j
  obtain ⟨h,second⟩ := place s k
  have := card_le_card (show S ⊆ row L r ∩ row L s from
    fun _ t => mem_inter.mpr ⟨first t,second t⟩)
  have := (ten_cut ok (residual_of_layer ok) ne l h (by omega)).1
  have := card_union_add_card_inter (row L r) (row L s)
  omega

end Erdos151.MarkSums.TripleBlocks
