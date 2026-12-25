import StandardAnchor
open Finset Classical GraphClassRows WindowStructure SeedTwoHub
namespace ShapeReduction
variable {n:ℕ}
theorem anchor_partition_count (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (a b:Fin n) (hab:a≠b) :
    (wing G a b).card+(wing G b a).card+(common G a b).card+(residual G a b).card+2=n := by
  classical
  let A:=wing G a b
  let B:=wing G b a
  let C:=common G a b
  let R:=residual G a b
  have hAB:Disjoint A B:=by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  have hABC:Disjoint (A∪B) C:=by
    rw [Finset.disjoint_left]
    intro x hx hy
    rcases mem_union.mp hx with hx|hx
    · exact (mem_sdiff.mp hx).2 (mem_inter.mp hy).2
    · exact (mem_sdiff.mp hx).2 (mem_inter.mp hy).1
  have hABCR:Disjoint (A∪B∪C) R:=by
    rw [Finset.disjoint_left]
    intro x hx hy
    have hno: x∉hubNeighbors G a b∪hubNeighbors G b a:=(mem_sdiff.mp hy).2
    rcases mem_union.mp hx with hx|hx
    · rcases mem_union.mp hx with hx|hx
      · exact hno (mem_union_left _ (mem_sdiff.mp hx).1)
      · exact hno (mem_union_right _ (mem_sdiff.mp hx).1)
    · exact hno (mem_union_left _ (mem_inter.mp hx).1)
  have hpart:A∪B∪C∪R=outside a b:=by
    ext x
    constructor
    · intro h
      rcases mem_union.mp h with h|h
      · rcases mem_union.mp h with h|h
        · rcases mem_union.mp h with h|h
          · exact hubNeighbors_subset G a b (mem_sdiff.mp h).1
          · exact hubNeighbors_subset_swap G a b (mem_sdiff.mp h).1
        · exact hubNeighbors_subset G a b (mem_inter.mp h).1
      · exact (mem_sdiff.mp h).1
    · intro h
      have hxb:x≠b:=(mem_erase.mp h).1
      have hxa:x≠a:=(mem_erase.mp (mem_erase.mp h).2).1
      rcases outside_partition G a b x hxa hxb with h|h|h|h
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ h))
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ h))
      · exact mem_union_left _ (mem_union_right _ h)
      · exact mem_union_right _ h
  have hh:=congrArg Finset.card hpart
  rw [card_union_of_disjoint hABCR,card_union_of_disjoint hABC,card_union_of_disjoint hAB] at hh
  have h:=outside_card a b hab
  rw [Fintype.card_fin] at h
  have hn:2≤n:=by
    have hh:=card_le_card (subset_univ ({a,b}:Finset (Fin n)))
    rw [card_pair hab,card_univ,Fintype.card_fin] at hh
    exact hh
  change A.card+B.card+C.card+R.card+2=n
  omega
theorem anchor_relabel_exists (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (v a b:Fin n)
    (hab:a≠b) (hv:G.neighborFinset v={a,b}) :
    ∃ e:Fin n≃Fin n,∀ x, anchorTag G v a b (e x)=standardAnchorTag (wing G a b).card (wing G b a).card (residual G a b).card x := by
  classical
  let A:=wing G a b
  let B:=wing G b a
  let R:=residual G a b
  let C:=common G a b
  have hva:G.Adj v a:=(G.mem_neighborFinset v a).mp (by rw [hv]; simp)
  have hvb:G.Adj v b:=(G.mem_neighborFinset v b).mp (by rw [hv]; simp)
  have hvC:v∈C:=mem_inter.mpr ⟨mem_erase.mpr ⟨hvb.ne,(G.mem_neighborFinset a v).mpr hva.symm⟩,mem_erase.mpr ⟨hva.ne,(G.mem_neighborFinset b v).mpr hvb.symm⟩⟩
  have hc:1≤C.card:=card_pos.mpr ⟨v,hvC⟩
  have hp:=anchor_partition_count G a b hab
  change A.card+B.card+C.card+R.card+2=n at hp
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩:=anchorTag_fibers G v a b hab hv
  obtain ⟨g0,g1,g2,g3,g4,g5,g6⟩:=standardAnchorTag_counts (n:=n) A.card B.card R.card (by omega)
  have hc6:((univ:Finset (Fin n)).filter (fun x=>anchorTag G v a b x=6)).card=n-(3+A.card+B.card+R.card):=by
    rw [h6,card_erase_of_mem hvC]
    omega
  apply relabel_histogram (standardAnchorTag A.card B.card R.card) (anchorTag G v a b)
  intro i
  fin_cases i
  · change (univ.filter (fun x:Fin n=>standardAnchorTag A.card B.card R.card x=(0:Fin 7))).card=(univ.filter (fun y:Fin n=>anchorTag G v a b y=(0:Fin 7))).card
    rw [g0,h0,card_singleton]
  · change (univ.filter (fun x:Fin n=>standardAnchorTag A.card B.card R.card x=(1:Fin 7))).card=(univ.filter (fun y:Fin n=>anchorTag G v a b y=(1:Fin 7))).card
    rw [g1,h1,card_singleton]
  · change (univ.filter (fun x:Fin n=>standardAnchorTag A.card B.card R.card x=(2:Fin 7))).card=(univ.filter (fun y:Fin n=>anchorTag G v a b y=(2:Fin 7))).card
    rw [g2,h2,card_singleton]
  · change (univ.filter (fun x:Fin n=>standardAnchorTag A.card B.card R.card x=(3:Fin 7))).card=(univ.filter (fun y:Fin n=>anchorTag G v a b y=(3:Fin 7))).card
    rw [g3,h3]
  · change (univ.filter (fun x:Fin n=>standardAnchorTag A.card B.card R.card x=(4:Fin 7))).card=(univ.filter (fun y:Fin n=>anchorTag G v a b y=(4:Fin 7))).card
    rw [g4,h4]
  · change (univ.filter (fun x:Fin n=>standardAnchorTag A.card B.card R.card x=(5:Fin 7))).card=(univ.filter (fun y:Fin n=>anchorTag G v a b y=(5:Fin 7))).card
    rw [g5,h5]
  · change (univ.filter (fun x:Fin n=>standardAnchorTag A.card B.card R.card x=(6:Fin 7))).card=(univ.filter (fun y:Fin n=>anchorTag G v a b y=(6:Fin 7))).card
    rw [g6,hc6]
#print axioms anchor_partition_count
#print axioms anchor_relabel_exists
end ShapeReduction
