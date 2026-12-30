import MathProofs.Erdos151.RamseyDegree97
import MathProofs.Erdos151.RamseyLinks

/-! At the 64-edge boundary with minimum degree five, the three sixes induce
one edge or a path. Counting their incident edges determines the number of
19/38 roots and gives a second deletion of order eighteen in either case. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts.Join97
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}

def highs (G : SimpleGraph V) (S : Finset V) :=
  S.filter fun x => (neighborsIn G S x).card = 6

theorem high_sum (h : Thin G S 7) (n : S.card = 25) (budget : mass G S ≤ 128)
    (min : ∀ x ∈ S, 5 ≤ (neighborsIn G S x).card) (v : V) :
    rowsum G S v = (neighborsIn G S v).card * 5 + (neighborsIn G (highs G S) v).card := by
  have line (x : V) (j : x ∈ neighborsIn G S v) :
      (neighborsIn G S x).card = 5 + (if x ∈ highs G S then 1 else 0) := by
    have i := (mem_neighbors.mp j).1
    have := degree_bound h n budget min i
    have := min x i
    simp only [highs,mem_filter,i,true_and]
    split <;> omega
  have eq : (neighborsIn G S v).filter (· ∈ highs G S) = neighborsIn G (highs G S) v := by
    ext x
    simp only [highs,mem_neighbors,mem_filter]
    tauto
  have t := sum_congr (s₁ := neighborsIn G S v) rfl line
  rwa [sum_add_distrib,sum_const,smul_eq_mul,← card_filter,eq,← rowsum] at t

/-- Each five adjacent to a six is counted exactly once. -/
theorem count38 (h : Thin G S 7) (n : S.card = 25) (budget : mass G S ≤ 128)
    (min : ∀ x ∈ S, 5 ≤ (neighborsIn G S x).card) :
    (roots38 G S).card + mass G (highs G S) = 18 := by
  let H := highs G S
  have m := (many38 h n budget).1
  have size : H.card = 3 := (degrees h n budget min).1
  have line (x : V) (i : x ∈ S) : (neighborsIn G H x).card =
      (if (neighborsIn G S x).card = 5 ∧ mass G (dual G S x) = 76 then 1 else 0) +
      (if (neighborsIn G S x).card = 6 then (neighborsIn G H x).card else 0) := by
    have d := degree_bound h n budget min i
    have := min x i
    by_cases six : (neighborsIn G S x).card = 6
    · simp [six]
    have five : (neighborsIn G S x).card = 5 := by omega
    have := neighbor_sum h n budget i five
    have := h.mass_split i
    have eq := high_sum h n budget min x
    rw [five] at eq
    unfold H
    split <;> omega
  have t := sum_congr (s₁ := S) rfl line
  rw [incidence_flip,sum_add_distrib,← card_filter,← sum_filter] at t
  have all : (∑ x ∈ H, (neighborsIn G S x).card) = ∑ _ ∈ H, 6 :=
    sum_congr rfl (fun _ j => (mem_filter.mp j).2)
  rw [sum_const,smul_eq_mul,size] at all
  exact t.symm.trans all

/-- Three independent sixes would give an independent eight by replacing
one of them by all its neighbors. -/
theorem high_edge (h : Thin G S 7) (n : S.card = 25) (budget : mass G S ≤ 128)
    (min : ∀ x ∈ S, 5 ≤ (neighborsIn G S x).card) :
    ∃ a ∈ highs G S, ∃ b ∈ highs G S, G.Adj a b := by
  let H := highs G S
  obtain ⟨size,_,few⟩ := degrees h n budget min
  change H.card = 3 at size
  by_contra! none
  have ind : Independent G H := fun _ _ i j => none _ i _ j
  obtain ⟨v,i⟩ := card_pos.mp (show 0 < H.card by omega)
  obtain ⟨iv,d⟩ := mem_filter.mp i
  have sub : H.erase v ⊆ dual G S v := by
    intro x j
    obtain ⟨ne,u⟩ := mem_erase.mp j
    exact mem_dual.mpr ⟨(mem_filter.mp u).1,ne,ind i u⟩
  have t := h.substitute (T := ∅) iv sub (ind.subset (erase_subset _ _)) (by
    intro x j y p
    obtain ⟨ne,u⟩ := mem_erase.mp j
    obtain ⟨k,vy,xy⟩ := mem_label.mp p
    have dy : (neighborsIn G S y).card = 5 := by
      have := min y k
      have := degree_bound h n budget min k
      have no : (neighborsIn G S y).card ≠ 6 := fun e => ind i (mem_filter.mpr ⟨k,e⟩) vy
      omega
    exact (ne (card_le_one_iff.mp (few y k dy)
      (mem_filter.mpr ⟨mem_neighbors.mpr ⟨(mem_filter.mp u).1,xy.symm⟩,(mem_filter.mp u).2⟩)
      (mem_filter.mpr ⟨mem_neighbors.mpr ⟨iv,vy.symm⟩,d⟩))).elim)
  rw [card_erase_of_mem i,size,card_empty,d] at t
  omega

omit [Fintype V] in
private theorem endpoint {H : Finset V} (h : Thin G H 7) (size : H.card = 3)
    (edge : ∃ a ∈ H, ∃ b ∈ H, G.Adj a b) :
    ∃ v ∈ H, (neighborsIn G H v).card = 1 := by
  obtain ⟨a,i,b,j,e⟩ := edge
  have dis : Disjoint (neighborsIn G H a) (neighborsIn G H b) := by
    refine disjoint_left.mpr fun _ p q =>
      h.tf i j (mem_neighbors.mp p).1 e (mem_neighbors.mp p).2 (mem_neighbors.mp q).2
  have ub := card_le_card (show neighborsIn G H a ∪ neighborsIn G H b ⊆ H from
    union_subset (filter_subset _ _) (filter_subset _ _))
  rw [card_union_of_disjoint dis,size] at ub
  have pa : 0 < (neighborsIn G H a).card := card_pos.mpr ⟨b,mem_neighbors.mpr ⟨j,e⟩⟩
  have pb : 0 < (neighborsIn G H b).card := card_pos.mpr ⟨a,mem_neighbors.mpr ⟨i,e.symm⟩⟩
  by_cases c : (neighborsIn G H a).card = 1
  · exact ⟨a,i,c⟩
  exact ⟨b,j,by omega⟩

def sixCut (G : SimpleGraph V) (S : Finset V) (c : ℕ) : Prop :=
  ∃ v ∈ S, (neighborsIn G S v).card = 6 ∧
    (dual G S v).card = 18 ∧ mass G (dual G S v) = 2*c

/-- A six with one high neighbor leaves 33 edges. The other deletion
distinguishes the one-edge case from the two-edge case. -/
theorem high_cuts (h : Thin G S 7) (n : S.card = 25) (budget : mass G S ≤ 128)
    (min : ∀ x ∈ S, 5 ≤ (neighborsIn G S x).card) :
    sixCut G S 33 ∧
    (((roots38 G S).card = 16 ∧ sixCut G S 34) ∨
     ((roots38 G S).card = 14 ∧ sixCut G S 32)) := by
  let H := highs G S
  have size : H.card = 3 := (degrees h n budget min).1
  have thin : Thin G H 7 := h.restrict (filter_subset _ _)
  obtain ⟨v,i,one⟩ := endpoint thin size (high_edge h n budget min)
  have cuts (x : V) (j : x ∈ H) (c : ℕ) (eq : c + (neighborsIn G H x).card = 34) :
      sixCut G S c := by
    obtain ⟨k,d⟩ := mem_filter.mp j
    have := dual_size (G := G) k
    have := h.mass_split k
    have := (many38 h n budget).1
    have line := high_sum h n budget min x
    rw [d] at line
    unfold H at eq
    exact ⟨x,k,d,by omega,by omega⟩
  refine ⟨cuts v i 33 (by omega),?_⟩
  have small : (dual G H v).card ≤ 1 := by have := dual_size (G := G) i; omega
  have ind : Independent G (dual G H v) := fun _ _ a b e => e.ne (card_le_one_iff.mp small a b)
  have zero : mass G (dual G H v) = 0 := links_independent ind
  obtain ⟨w,only⟩ := card_eq_one.mp one
  have wv := mem_neighbors.mp (show w ∈ neighborsIn G H v by rw [only]; exact mem_singleton_self _)
  have p : 0 < (neighborsIn G H w).card := card_pos.mpr ⟨v,mem_neighbors.mpr ⟨i,wv.2.symm⟩⟩
  have := dual_size (G := G) wv.1
  have eq := thin.mass_split i
  rw [zero,rowsum,only,sum_singleton] at eq
  have count : (roots38 G S).card + mass G H = 18 := count38 h n budget min
  by_cases two : (neighborsIn G H w).card = 2
  · exact .inr ⟨by omega,cuts w wv.1 32 (by omega)⟩
  have iso : ∃ z ∈ H, (neighborsIn G H z).card = 0 := by
    by_contra! no
    have t := sum_le_sum (s := H) (fun z j => show 1 ≤ (neighborsIn G H z).card from Nat.pos_of_ne_zero (no z j))
    rw [sum_const,smul_eq_mul,← mass] at t
    omega
  obtain ⟨z,j,none⟩ := iso
  exact .inl ⟨by omega,cuts z j 34 (by omega)⟩

end Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts.Join97
