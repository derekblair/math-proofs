import MathProofs.TomarPencil.SlotStructure

/-! For a fixed direction group spread choices by their unique affine
block in that direction. A vertex is a local packing of nine candidates.
Join two vertices exactly when their anchor blocks differ and the sets
of covered pairs are disjoint. -/
namespace TomarPencil
open Finset
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {T : TD P L}

namespace TD.Skeleton
variable {S : T.Skeleton} {U : Finset P} {o : P} {t : L} {F G : Finset (Finset L)}

def anchors (S : T.Skeleton) (o : P) := S.cols.biUnion fun U => S.bundle U o

def used (S : T.Skeleton) (F : Finset (Finset L)) := F.biUnion fun R => pairsOf (S.complete R)

def Vertex (S : T.Skeleton) (t : L) (F : Finset (Finset L)) : Prop :=
  F ⊆ S.candidates ∧ F.card = 9 ∧ S.Separate F ∧ (∀ R ∈ F, t ∈ S.complete R) ∧
    ∀ l, (l,t) ∈ S.targets → ∃ R ∈ F, l ∈ S.complete R

def Clique (S : T.Skeleton) (o : P) (t : L) (F : Finset (Finset L)) : Prop :=
  ∃ f : L → Finset (Finset L), f t = F ∧ (∀ m ∈ S.anchors o, S.Vertex m (f m)) ∧
    ∀ m ∈ S.anchors o, ∀ n ∈ S.anchors o, m ≠ n → Disjoint (S.used (f m)) (S.used (f n))

theorem twelve (S : T.Skeleton) (a : o ∈ S.axisPts) : (S.anchors o).card = 12 := by
  have sep : (↑S.cols : Set (Finset P)).PairwiseDisjoint (fun U => S.bundle U o) :=
    fun _ u _ v n => disjoint_left.mpr fun _ g h => S.split_blocks u v n a g h rfl
  rw [anchors,card_biUnion sep,sum_congr rfl (fun _ u => S.bundle_card u a),
    sum_const,S.cols_card]
  decide

theorem extend_family (sub : F ⊆ S.candidates) (sep : S.Separate F)
    {pivot} (ok : (S.afterNine F pivot).Nonempty) :
    ∃ G ⊆ S.candidates, F ⊆ G ∧ S.Separate G ∧
      ∀ p ∈ S.targets, ∃ R ∈ G, p ∈ pairsOf (S.complete R) := by
  obtain ⟨m,h⟩ := ok
  obtain ⟨B,b,_,s,e⟩ := extract_candidates (S := S) (ExactCover.pick pivot h)
  change S.used B = S.targets \ S.used F at e
  have away : Disjoint (S.used B) (S.used F) := by rw [e]; exact sdiff_disjoint
  refine ⟨F ∪ B,union_subset sub b,subset_union_left,?_,?_⟩
  · intro R r A i p c d
    rcases mem_union.mp r with r|r <;> rcases mem_union.mp i with i|i
    · exact sep _ r _ i _ c d
    · exact (disjoint_left.mp away (mem_biUnion.mpr ⟨A,i,d⟩) (mem_biUnion.mpr ⟨R,r,c⟩)).elim
    · exact (disjoint_left.mp away (mem_biUnion.mpr ⟨R,r,c⟩) (mem_biUnion.mpr ⟨A,i,d⟩)).elim
    exact s _ r _ i _ c d
  intro p k
  by_cases j : p ∈ S.used F
  · obtain ⟨R,r,i⟩ := mem_biUnion.mp j
    exact ⟨R,mem_union_left _ r,i⟩
  obtain ⟨R,r,i⟩ := mem_biUnion.mp (show p ∈ S.used B from e.symm ▸ mem_sdiff.mpr ⟨k,j⟩)
  exact ⟨R,mem_union_right _ r,i⟩

theorem clique_of_success (a : o ∈ S.axisPts) (g : t ∈ S.anchors o)
    (v : S.Vertex t F) {pivot} (ok : (S.afterNine F pivot).Nonempty) :
    S.Clique o t F := by
  obtain ⟨G,sub,fg,sep,hit⟩ := extend_family v.1 v.2.2.1 ok
  let f (m : L) := G.filter fun R => m ∈ S.complete R
  have vertex (m) (j : m ∈ S.anchors o) : S.Vertex m (f m) := by
    obtain ⟨V,w,k⟩ := mem_biUnion.mp j
    obtain ⟨X,x⟩ := card_pos.mp (show 0 < (S.cols.erase V).card by
      rw [card_erase_of_mem w,S.cols_card]; decide)
    have sm : f m ⊆ G := filter_subset _ _
    have se : S.Separate (f m) := fun _ u _ z => sep _ (sm u) _ (sm z)
    have onLine : ∀ R ∈ f m, m ∈ S.complete R := fun _ r => (mem_filter.mp r).2
    have covers : ∀ l, (l,m) ∈ S.targets → ∃ R ∈ f m, l ∈ S.complete R := by
      intro l i
      obtain ⟨R,r,p⟩ := hit _ i
      exact ⟨R,mem_filter.mpr ⟨r,(pair_iff.mp p).2.1⟩,(pair_iff.mp p).1⟩
    obtain ⟨n,u⟩ := mem_erase.mp x
    exact ⟨sm.trans sub,le_antisymm (at_most_nine w u n.symm a k (sm.trans sub) se onLine)
      (at_least_nine w a k (sm.trans sub) covers),se,onLine,covers⟩
  refine ⟨f,?_,vertex,?_⟩
  · exact (eq_of_subset_of_card_le (fun R r => mem_filter.mpr ⟨fg r,v.2.2.2.1 R r⟩)
      (show (f t).card ≤ F.card by rw [(vertex _ g).2.1,v.2.1])).symm
  intro m i n j ne
  refine disjoint_left.mpr fun p c d => ?_
  obtain ⟨R,r,u⟩ := mem_biUnion.mp c
  obtain ⟨A,b,w⟩ := mem_biUnion.mp d
  obtain ⟨z,h⟩ := mem_filter.mp r
  obtain ⟨y,l⟩ := mem_filter.mp b
  have e := sep _ z _ y _ u w
  subst A
  obtain ⟨_,_,i⟩ := mem_biUnion.mp i
  obtain ⟨_,_,j⟩ := mem_biUnion.mp j
  exact disjoint_left.mp (S.apart_complete (sub z) h l ne)
    (mem_filter.mp i).2.2.1 (mem_filter.mp j).2.2.1

end TD.Skeleton

/-- Only a clique through the prescribed vertex needs to be ruled out.
No search or pivot occurs in this test. See `cliqueCases` in AlignedExclusion. -/
def CliqueCases (P L : Type*) [DecidableEq P] [DecidableEq L] : Prop :=
  ∀ T : TD P L, ∀ S : T.Skeleton, S.Regular → ∀ U D,
    T.Pieces S.extra U D → T.Squares S.extra U D → ∀ o ∈ S.axisPts,
      (∀ Y ∈ D, ∀ V ∈ S.cols, S.Straight Y V o) →
      (∀ Q : S.Selection U D o, Q.Matching ∧ Q.Classified) →
      ExactCover.Divisible S.pool S.targets → ∀ F, S.Packing U D o F →
      ExactCover.Divisible S.pool (S.targets \ S.used F) →
      ∀ t ∈ S.bundle U o, (∀ Y ∈ D, S.weight Y t = 3) → S.Vertex t F → ¬ S.Clique o t F

theorem classified_of_cliques (h : CliqueCases P L) : ClassifiedCases P L := by
  classical
  intro T S reg U D p s o a b test div F pack
  let pivot : ExactCover.Pivot (L × L) := fun _ v => ⟨v.choose,v.choose_spec⟩
  refine ⟨pivot,?_⟩
  by_contra n
  have ok := nonempty_iff_ne_empty.mpr n
  have claim := h T S reg U D p s o a b test div F pack (ExactCover.divisible ok)
  obtain ⟨t,g,w,sub,c,sep,k,hit,_⟩ := pack
  have vertex : S.Vertex t F := ⟨sub,c,sep,k,hit⟩
  have i : t ∈ S.anchors o := mem_biUnion.mpr ⟨U,mem_erase.mpr ⟨p.ne,p.common⟩,g⟩
  exact claim t g w vertex
    (TD.Skeleton.clique_of_success a i vertex ok)

theorem packing_of_cliques (h : CliqueCases P L) : PackingCases P L :=
  packing_of_classified (classified_of_cliques h)

end TomarPencil
