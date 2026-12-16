import MathProofs.TomarPencil.TargetCount

/-! Twelve compatible vertices automatically cover every target. Thus the
graph criterion is exact even with one vertex prescribed. -/
namespace TomarPencil.TD.Skeleton
open Finset
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {T : TD P L}
  {S : T.Skeleton} {t : L} {o : P} {F : Finset (Finset L)}

theorem Vertex.size (v : S.Vertex t F) : (S.used F).card = 810 := by
  have sep : (↑F : Set (Finset L)).PairwiseDisjoint (fun R => pairsOf (S.complete R)) :=
    fun _ i _ j n => disjoint_left.mpr fun _ u w => n (v.2.2.1 _ i _ j _ u w)
  have size (R) (i : R ∈ F) : (pairsOf (S.complete R)).card = 90 := by
    have p := pairs_count (S.complete R)
    rw [(mem_filter.mp (v.1 i)).2.1] at p
    omega
  rw [used,card_biUnion sep,sum_congr rfl size,sum_const,v.2.1]
  decide

theorem Clique.covers_at (a : o ∈ S.axisPts) {G : L → Finset (Finset L)}
    (v : ∀ s ∈ S.anchors o, S.Vertex s (G s))
    (d : ∀ s ∈ S.anchors o, ∀ t ∈ S.anchors o, s ≠ t → Disjoint (S.used (G s)) (S.used (G t))) :
    (S.anchors o).biUnion (fun s => S.used (G s)) = S.targets := by
  have sep : (↑(S.anchors o) : Set L).PairwiseDisjoint (fun s => S.used (G s)) :=
    fun _ j _ k n => d _ j _ k n
  refine eq_of_subset_of_card_le ?_ ?_
  · intro p j
    obtain ⟨s,k,u⟩ := mem_biUnion.mp j
    obtain ⟨R,r,b⟩ := mem_biUnion.mp u
    exact (mem_filter.mp ((v s k).1 r)).2.2 b
  rw [S.targets_card,card_biUnion sep,sum_congr rfl (fun m k => (v m k).size),
    sum_const,S.twelve a]
  decide

theorem Clique.covers (h : S.Clique o t F) (a : o ∈ S.axisPts) (i : t ∈ S.anchors o) :
    ∃ G ⊆ S.candidates, G.card ≤ 108 ∧ S.Separate G ∧ F ⊆ G ∧
      ∀ p ∈ S.targets, ∃ R ∈ G, p ∈ pairsOf (S.complete R) := by
  obtain ⟨f,e,v,d⟩ := h
  let G := (S.anchors o).biUnion f
  have all := Clique.covers_at a v d
  have bound : G.card ≤ 108 := by
    apply card_biUnion_le.trans
    rw [sum_congr rfl (fun m k => (v m k).2.1),sum_const,S.twelve a]
    decide
  refine ⟨G,biUnion_subset.mpr (fun m k => (v m k).1),bound,?_,?_,?_⟩
  · intro R r A j p u w
    obtain ⟨m,b,c⟩ := mem_biUnion.mp r
    obtain ⟨n,g,k⟩ := mem_biUnion.mp j
    by_cases ne : m = n
    · subst n
      exact (v m b).2.2.1 _ c _ k _ u w
    exact (disjoint_left.mp (d m b n g ne) (mem_biUnion.mpr ⟨R,c,u⟩)
      (mem_biUnion.mpr ⟨A,k,w⟩)).elim
  · intro R r
    exact mem_biUnion.mpr ⟨t,i,by rwa [e]⟩
  intro p j
  rw [← all] at j
  obtain ⟨m,k,u⟩ := mem_biUnion.mp j
  obtain ⟨R,r,b⟩ := mem_biUnion.mp u
  exact ⟨R,mem_biUnion.mpr ⟨m,k,r⟩,b⟩

theorem afterNine_iff (a : o ∈ S.axisPts) (i : t ∈ S.anchors o)
    (v : S.Vertex t F) (pivot : ExactCover.Pivot (L × L)) :
    (S.afterNine F pivot).Nonempty ↔ S.Clique o t F := by
  refine ⟨clique_of_success a i v,fun h => ?_⟩
  obtain ⟨G,sub,bound,sep,fg,hit⟩ := h.covers a i
  exact afterNine_nonempty sub bound sep hit fg v.2.1 pivot

end TomarPencil.TD.Skeleton

namespace TomarPencil
open Finset
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {T : TD P L} {S : T.Skeleton}
  {U : Finset P} {D : Finset (Finset P)} {o : P} {t : L} {F : Finset (Finset L)}

theorem TD.Skeleton.Clique.live (h : S.Clique o t F) (a : o ∈ S.axisPts)
    (i : t ∈ S.anchors o) : ¬ S.Rejected := by
  rintro ⟨pivot,e⟩
  obtain ⟨G,sub,bound,sep,_,hit⟩ := h.covers a i
  have part (p) (j : p ∈ S.targets) : ∃! R, R ∈ G ∧ p ∈ TD.pairsOf (S.complete R) := by
    obtain ⟨R,r,k⟩ := hit _ j
    exact ⟨R,⟨r,k⟩,fun _ b => sep _ b.1 _ r _ b.2 k⟩
  obtain ⟨m,k,_⟩ := ExactCover.exhaustive S.pool (fun _ => 0) pivot
    (fun R => TD.pairsOf (S.complete R)) (fun _ => True) (S := S.targets) bound
    (fun R r => ⟨mem_image.mpr ⟨R,sub r,rfl⟩,(mem_filter.mp (sub r)).2.2,fun _ _ => trivial⟩) part
  exact (show (S.search pivot).Nonempty from ⟨m,k⟩).ne_empty e

/-- One failed local condition rejects the whole spread search. -/
theorem TD.Skeleton.reject_pattern (Q : S.Selection U D o) (reg : S.Regular)
    (bad : ¬ Q.Classified) : S.Rejected := by
  by_contra n
  exact bad (Q.classify reg (fun R => R.matching n))

/-- In particular, one anchor without a local packing suffices. -/
theorem TD.Skeleton.reject_anchor (p : T.Pieces S.extra U D) (a : o ∈ S.axisPts)
    (lines : ∀ Y ∈ D, ∀ V ∈ S.cols, S.Straight Y V o)
    (i : t ∈ S.anchors o) (none : ∀ F, ¬ S.Vertex t F) : S.Rejected := by
  classical
  by_contra n
  obtain ⟨G,⟨m,g,_,sub,c,sep,k,hit,_⟩,ok⟩ := TD.Skeleton.packing n p a lines
  have j : m ∈ S.anchors o := mem_biUnion.mpr ⟨U,mem_erase.mpr ⟨p.ne,p.common⟩,g⟩
  let pivot : ExactCover.Pivot (L × L) := fun _ v => ⟨v.choose,v.choose_spec⟩
  obtain ⟨f,_,v,_⟩ := TD.Skeleton.clique_of_success a j
    (show S.Vertex m G from ⟨sub,c,sep,k,hit⟩) (ok pivot)
  exact none _ (v _ i)

theorem cliques_iff_parallel : CliqueCases P L ↔ ParallelCases P L := by
  refine ⟨fun h => parallel_of_packing (packing_of_cliques h),?_⟩
  intro h T S reg U D p s o a lines _ _ F _ _ t g _ _ clique
  have i : t ∈ S.anchors o := mem_biUnion.mpr ⟨U,mem_erase.mpr ⟨p.ne,p.common⟩,g⟩
  exact clique.live a i (h T S reg U D p s o a lines)

theorem cliques_iff_packing : CliqueCases P L ↔ PackingCases P L :=
  ⟨packing_of_cliques,fun h => cliques_iff_parallel.mpr (parallel_of_packing h)⟩

end TomarPencil
