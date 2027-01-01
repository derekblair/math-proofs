import MathProofs.Erdos151.RamseyPocketTriple

/-! Inside a triple, neighbors of a pair vertex lie in the one
pocket opposite it. Vertices reaching two such neighborhoods lie
together in the third pocket and are independent. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Frozen

variable {A : SimpleGraph (Fin 34)} {B D Z K : Finset (Fin 34)} {z a b x y : Fin 34}

def reaches (A : SimpleGraph (Fin 34)) (D : Finset (Fin 34)) (x a : Fin 34) : Prop :=
  ∃ v ∈ neighborsIn A D a, A.Adj x v

structure PocketTraces (A : SimpleGraph (Fin 34)) (D Z : Finset (Fin 34)) : Prop where
  separate : (Z : Set (Fin 34)).PairwiseDisjoint (neighborsIn A D)
  common : ∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → ∀ x ∈ D, ∀ y ∈ D,
    reaches A D x a → reaches A D x b → reaches A D y a → reaches A D y b → ¬ A.Adj x y

private theorem opposite_trace (p : PairShape A B z) (three : K.card = 3)
    (i : a ∈ pairsWithin A B z K) (k : b ∈ K) (j : x ∈ pocket A B b) (e : A.Adj a x) :
    neighborsIn A B a = K.erase b := by
  have edge : A.Adj x b :=
    (mem_neighbors.mp (show b ∈ neighborsIn A B x by rw [(mem_filter.mp j).2]; simp)).2
  obtain ⟨u,v⟩ := mem_filter.mp i
  apply eq_of_subset_of_card_le
  · intro w m
    refine mem_erase.mpr ⟨?_,v m⟩
    intro eq
    subst w
    exact p.thin.tf (mem_univ a) (mem_univ x) (mem_univ b) e (mem_neighbors.mp m).2 edge
  rw [card_erase_of_mem k,three,p.two a u] <;> decide

private theorem reached_trace (p : PairShape A B z) (three : K.card = 3)
    (i : a ∈ pairsWithin A B z K) (k : b ∈ K) (j : x ∈ pocket A B b)
    (r : reaches A (K.biUnion (pocket A B)) x a) : b ∈ neighborsIn A B a := by
  obtain ⟨v,m,e⟩ := r
  obtain ⟨u,t⟩ := mem_neighbors.mp m
  obtain ⟨c,l,n⟩ := mem_biUnion.mp u
  rw [opposite_trace p three i l n t]
  refine mem_erase.mpr ⟨?_,k⟩
  intro eq
  subst c
  exact pocket_ind p.thin p.ind b (mem_union_left _ j) (mem_union_left _ n) e

theorem PairShape.pocket_traces (p : PairShape A B z) (three : K.card = 3) :
    PocketTraces A (K.biUnion (pocket A B)) (pairsWithin A B z K) := by
  constructor
  · intro a i b j ne
    apply disjoint_left.mpr
    intro x u v
    obtain ⟨m,e⟩ := mem_neighbors.mp u
    obtain ⟨c,k,n⟩ := mem_biUnion.mp m
    exact ne (p.inj (mem_filter.mp i).1 (mem_filter.mp j).1
      ((opposite_trace p three i k n e).trans
        (opposite_trace p three j k n (mem_neighbors.mp v).2).symm))
  intro a i b j ne x u y v xa xb ya yb e
  obtain ⟨c,k,m⟩ := mem_biUnion.mp u
  obtain ⟨d,l,n⟩ := mem_biUnion.mp v
  have diff : c ≠ d := by
    intro same
    subst d
    exact pocket_ind p.thin p.ind c (mem_union_left _ m) (mem_union_left _ n) e
  have eq (w) (t : w ∈ pairsWithin A B z K)
      (s : reaches A (K.biUnion (pocket A B)) x w)
      (r : reaches A (K.biUnion (pocket A B)) y w) : neighborsIn A B w = {c,d} := by
    symm
    exact eq_of_subset_of_card_le
      (insert_subset (reached_trace p three t k m s)
        (singleton_subset_iff.mpr (reached_trace p three t l n r)))
      (by rw [p.two w (mem_filter.mp t).1,card_pair_eq_two_iff.mpr diff] <;> decide)
  exact ne (p.inj (mem_filter.mp i).1 (mem_filter.mp j).1 ((eq a i xa ya).trans (eq b j xb yb).symm))

end Erdos151.Frozen
