import MathProofs.Erdos151.RamseyLeafReach

/-! If two independent sixes miss both ends of an edge on
sixes, the ends together must have four contacts with sixes. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.WalkDeficit.Five
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {x y z : Point}

variable {a b : Point}

private theorem union_pair {X Y U V R : Finset Point}
    (x : X ⊆ R) (y : Y ⊆ R) (u : U ⊆ R) (v : V ⊆ R) (d : Disjoint U V) :
    (X ∪ Y ∪ U).card + (X ∪ Y ∪ V).card ≤ R.card + X.card + Y.card := by
  have s := card_le_card (union_subset (union_subset (union_subset x y) u)
    (union_subset (union_subset x y) v))
  have i : (X ∪ Y ∪ U) ∩ (X ∪ Y ∪ V) ⊆ X ∪ Y := by
    intro w m
    by_contra out
    exact disjoint_left.mp d ((mem_union.mp (mem_inter.mp m).1).resolve_left out)
      ((mem_union.mp (mem_inter.mp m).2).resolve_left out)
  have := (card_le_card i).trans (card_union_le X Y)
  have := card_union_add_card_inter (X ∪ Y ∪ U) (X ∪ Y ∪ V)
  omega

theorem apart_edge (p : Five A L) (i : x ∈ triples L) (j : y ∈ triples L)
    (u : a ∈ triples L) (v : b ∈ triples L) (e : A.Adj a b)
    (xy : y ∈ dual A univ x)
    (xa : a ∈ dual A univ x) (ya : a ∈ dual A univ y)
    (xb : b ∈ dual A univ x) (yb : b ∈ dual A univ y) :
    4 ≤ ns A a + ns A b := by
  have sub (w) : hitsR A w ⊆ sevens A := filter_subset _ _
  have both : (seen A x y a).card + (seen A x y b).card ≤
      (sevens A).card + (hitsR A x).card + (hitsR A y).card :=
    union_pair (sub x) (sub y) (sub a) (sub b) (apart_neighbors p.rows.thin e (sevens A))
  have := (p.reach (p.sub i) (p.sub j) (p.sub u) xy xa ya).2
  have := (p.reach (p.sub i) (p.sub j) (p.sub v) xy xb yb).2
  have := (p.six_contacts (p.sub i)).2
  have := (p.six_contacts (p.sub j)).2
  have := (p.six_contacts (p.sub u)).2
  have := (p.six_contacts (p.sub v)).2
  have := (degree_counts p.rows.thin p.edges p.floor).2
  omega

theorem avoid_block (p : Five A L) {K : Label} (k : K.card = 3) (i : x ∈ block L K)
    (j : y ∈ triples L) (out : y ∉ block L K) : y ∈ dual A univ x := by
  refine mem_dual.mpr ⟨mem_univ _,fun eq => out (eq.symm ▸ i),fun e => out ?_⟩
  rcases mem_union.mp i with l|r
  · exact mem_union_right _ (opposite_class p.rows k l (mem_neighbors.mpr ⟨j,e⟩))
  have w := opposite_class p.rows (other_three k) r (mem_neighbors.mpr ⟨j,e⟩)
  rw [other_other] at w
  exact mem_union_left _ w

theorem pair_free (p : Five A L) {K : Label} (k : K.card = 3) (i : x ∈ cls L K)
    (j : y ∈ cls L K) (ne : x ≠ y) : y ∈ dual A univ x := by
  obtain ⟨w,t⟩ := card_pos.mp (show 0 < K.card by omega)
  refine mem_dual.mpr ⟨mem_univ _,ne.symm,fun e => ?_⟩
  exact disjoint_left.mp (p.rows.apart _ _ e) (show w ∈ L x by rw [mem_cls.mp i]; exact t)
    (by rw [mem_cls.mp j]; exact t)

end Erdos151.MarkSums.WalkDeficit.Five
