import MathProofs.Erdos151.RamseyPocketFifteen

/-! In the special 80-edge search the six pair vertices alone
must send at least seventeen edges into the remaining fifteen. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen

theorem Frozen.PairShape.seventeen {A : SimpleGraph (Fin 34)} {B I : Finset (Fin 34)}
    {z : Fin 34} (p : PairShape A B z) (s : I ⊆ others A B z)
    (n : I.card = 7) (pairs : pairVertices A B z ⊆ I)
    (need : 23 ≤ links A (others A B z \ I) I) :
    17 ≤ links A (pairVertices A B z) (others A B z \ I) := by
  let D := others A B z \ I
  have one : (I \ pairVertices A B z).card = 1 := by
    rw [card_sdiff_of_subset pairs,n,p.count]
  obtain ⟨x,eq⟩ := card_eq_one.mp one
  have mem : x ∈ I \ pairVertices A B z := by rw [eq]; exact mem_singleton_self _
  obtain ⟨i,j⟩ := mem_sdiff.mp mem
  have single : (neighborsIn A B x).card = 1 :=
    Classical.byContradiction fun ne => j (mem_filter.mpr ⟨s i,ne⟩)
  obtain ⟨y,u⟩ := card_eq_one.mp single
  have hit : y ∈ neighborsIn A B x := by rw [u]; exact mem_singleton_self _
  obtain ⟨b,edge⟩ := mem_neighbors.mp hit
  have src := (mem_sdiff.mp (s i)).1
  have ne : y ≠ z := by rintro rfl; exact (mem_dual.mp src).2.2 edge.symm
  have c := mem_erase.mpr ⟨ne,b⟩
  have dst : y ∈ dual A univ z := mem_dual.mpr ⟨mem_univ _,ne,p.ind p.root b⟩
  have out : y ∉ neighborsIn A D x := fun m =>
    (mem_sdiff.mp (mem_sdiff.mp (mem_neighbors.mp m).1).1).2 c
  have sub : insert y (neighborsIn A D x) ⊆ neighborsIn A (dual A univ z) x :=
    insert_subset (mem_neighbors.mpr ⟨dst,edge⟩) (filter_subset_filter _ (sdiff_subset.trans sdiff_subset))
  have high := (card_le_card sub).trans ((p.thin.away (mem_univ z)).deg src)
  rw [card_insert_of_notMem out] at high
  have a := links_add (G := A) (U := D)
    (show Disjoint (I \ pairVertices A B z) (pairVertices A B z) from sdiff_disjoint)
  rw [sdiff_union_of_subset pairs,eq,links_flip A I D] at a
  have bnd : links A {x} D = (neighborsIn A D x).card := by rw [links,sum_singleton]
  change 23 ≤ links A D I at need
  change 17 ≤ links A (pairVertices A B z) D
  omega

def PocketTest127 : Prop :=
  ∀ {G : SimpleGraph (Fin 34)} {B : Finset (Fin 34)} {z : Fin 34},
    PairShape G B z → 254 ≤ mass G univ → 150 ≤ mass G (dual G univ z) →
    (∀ K ⊆ B.erase z, K.card = 3 → 48 ≤ mass G (K.biUnion (pocket G B)) +
      4*links G (pairsWithin G B z K) (K.biUnion (pocket G B))) →
    (mass G (dual G univ z) ≤ 158 ∨
      (mass G (dual G univ z) = 160 ∧ ∃ I ⊆ others G B z,
        Independent G I ∧ I.card = 7 ∧ pairVertices G B z ⊆ I ∧
        let D := others G B z \ I
        D.card = 15 ∧ 23 ≤ links G D I ∧ mass G D ≤ 58 ∧ 17 ≤ links G (pairVertices G B z) D)) →
    False

theorem PocketTest127.reduce (test : PocketTest127) : GapPocketTest := by
  intro G B z p gaps small
  have low := p.thin.cut26_at_six (mem_univ z) p.cut.2.1 (by rw [p.cut.1]; decide)
  apply test p (p.thin.bound127 (by simp)) low gaps
  rcases small with e|⟨e,I,s,ind,n,pairs⟩
  · exact .inl e
  obtain ⟨size,need,cap⟩ := p.fifteen e s ind n
  exact .inr ⟨e,I,s,ind,n,pairs,size,need,cap,p.seventeen s n pairs need⟩

end Erdos151
