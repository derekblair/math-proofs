import MathProofs.Erdos151.RamseyPocketPairs

/-! For a triple of pockets use only the two-set caps, the cap
after adjoining the three pair vertices, and triangle freedom. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Frozen

variable {A : SimpleGraph (Fin 34)} {B D Z K : Finset (Fin 34)} {z : Fin 34}

structure PocketTriple (A : SimpleGraph (Fin 34)) (D Z : Finset (Fin 34)) : Prop where
  thin : Thin A (D ∪ Z) 6
  free : Independent A Z
  sep : Disjoint D Z
  size : D.card = 12
  three : Z.card = 3
  degree : ∀ x ∈ D, 2 ≤ (neighborsIn A D x).card

theorem PairShape.pocket_triple (p : PairShape A B z) (sub : K ⊆ B.erase z)
    (three : K.card = 3) : PocketTriple A (K.biUnion (pocket A B)) (pairsWithin A B z K) := by
  obtain ⟨h,free⟩ := p.triple sub three
  refine ⟨h,free,pockets_miss_pairs A B z K,?_,?_,?_⟩
  · have part : (K : Set (Fin 34)).PairwiseDisjoint (pocket A B) :=
      fun _ _ _ _ ne => pockets_disjoint A B ne
    have four (a) (i : a ∈ K) := (p.cut.2.2 a (sub i)).2
    rw [card_biUnion part,sum_congr rfl four,sum_const,smul_eq_mul,three]
  · rw [p.count_within sub,three]
  intro x i
  obtain ⟨a,j,u⟩ := mem_biUnion.mp i
  have reach (b) (m : b ∈ K.erase a) :
      ∃ y ∈ pocket A B b, y ∈ neighborsIn A (K.biUnion (pocket A B)) x := by
    obtain ⟨ne,k⟩ := mem_erase.mp m
    by_contra none
    have ind : Independent A (insert x (pocket A B b)) := by
      apply ((pocket_ind p.thin p.ind b).subset subset_union_left).insert_with
      exact fun y t e => none ⟨y,t,mem_neighbors.mpr ⟨mem_biUnion.mpr ⟨b,k,t⟩,e⟩⟩
    have bound := (p.joint (sub j) (sub k) ne.symm).cap _
      (insert_subset (mem_union_left _ u) subset_union_right) ind
    rw [card_insert_of_notMem (disjoint_left.mp (pockets_disjoint A B ne.symm) u),
      (p.cut.2.2 b (sub k)).2] at bound
    omega
  have two : (K.erase a).card = 2 := by rw [card_erase_of_mem j,three]
  obtain ⟨b,k,c,l,ne⟩ := one_lt_card.mp (show 1 < (K.erase a).card by omega)
  obtain ⟨v,r,m⟩ := reach b k
  obtain ⟨w,s,n⟩ := reach c l
  exact one_lt_card.mpr ⟨v,m,w,n,fun e => disjoint_left.mp (pockets_disjoint A B ne) r (e.symm ▸ s)⟩

namespace PocketTriple

theorem missed (p : PocketTriple A D Z) {U I : Finset (Fin 34)}
    (left : U ⊆ D) (right : I ⊆ Z) (none : ∀ x ∈ U, ∀ y ∈ I, ¬ A.Adj x y) :
    Thin A U (6 - I.card) := by
  refine ⟨(p.thin.restrict (left.trans subset_union_left)).tf,?_⟩
  intro S s ind
  have cap := p.thin.cap _ (union_subset_union (s.trans left) right)
    (ind.combine (p.free.subset right) (fun x i => none x (s i)))
  rw [card_union_of_disjoint ((p.sep.mono_left (s.trans left)).mono_right right)] at cap
  omega

/-- A partition of the twelve vertices into two independent sets
needs six contacts in total, even if the two sets have different sizes. -/
theorem bipartite (p : PocketTriple A D Z) {S T : Finset (Fin 34)} (part : S ∪ T = D)
    (dis : Disjoint S T) (l : Independent A S) (r : Independent A T) :
    6 ≤ links A Z D := by
  have each (U) (sub : U ⊆ D) (ind : Independent A U) : U.card ≤ 3 + links A U Z := by
    let M := U.biUnion (neighborsIn A Z)
    have inc : M ⊆ Z := by
      intro x i
      obtain ⟨_,_,j⟩ := mem_biUnion.mp i
      exact (mem_neighbors.mp j).1
    have h := p.missed sub (show Z \ M ⊆ Z from sdiff_subset) (by
      intro x i y j e
      exact (mem_sdiff.mp j).2 (mem_biUnion.mpr ⟨x,i,mem_neighbors.mpr ⟨(mem_sdiff.mp j).1,e⟩⟩))
    have := h.cap U (Subset.refl _) ind
    rw [card_sdiff_of_subset inc,p.three] at this
    have : M.card ≤ links A U Z := card_biUnion_le
    omega
  have a := each S (subset_union_left.trans part.subset) l
  have b := each T (subset_union_right.trans part.subset) r
  have size := p.size
  rw [← part,card_union_of_disjoint dis] at size
  rw [links_flip,← part,links_add dis]
  omega

theorem min_links (p : PocketTriple A D Z) {R : Finset (Fin 34)} (sub : R ⊆ D) :
    2*R.card ≤ links A R D := by
  have low := sum_le_sum (s := R) fun x i => p.degree x (sub i)
  rw [sum_const,smul_eq_mul,mul_comm] at low
  exact low

end PocketTriple
end Erdos151.Frozen
