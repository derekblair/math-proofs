import MathProofs.Erdos151.RamseyTwoFloors

/-! A single obstruction on 19 through 21 vertices. The rows need
only be independent. No budget, coverage or degree test on the rows
enters the remaining hypothesis. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace ActiveCuts

/-- Any six independent rows have a pair jointly missing an independent
six-set. The six indices are distinct but their rows may coincide. -/
def NoSix (V : Type*) : Prop :=
  ∀ {G : SimpleGraph V} {Q : Finset V}, Thin G Q 6 → 19 ≤ Q.card → Q.card ≤ 21 →
    mass G Q ≤ 2 * (8 * Q.card - 116) →
    ∀ W : Finset V, W.card = 6 → ∀ row : V → Finset V,
      (∀ w ∈ W, row w ⊆ Q ∧ Independent G (row w)) →
      ∃ a ∈ W, ∃ b ∈ W, a ≠ b ∧ ∃ I ⊆ Q, I.card = 6 ∧ Independent G I ∧
        Disjoint I (row a ∪ row b)

def cut27 (q : ℕ) := if q = 19 then 37 else if q = 20 then 45 else cutFloor 6 q
def cut29 (q : ℕ) := if q = 21 then 53 else cutFloor 6 q

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v : V}

theorem NoSix.lower (p : NoSix V) (h : Thin G S 7) (u : v ∈ S)
    (many : 6 ≤ (neighborsIn G S v).card) (lo : 19 ≤ (dual G S v).card)
    (hi : (dual G S v).card ≤ 21) :
    2 * (8 * (dual G S v).card - 115) ≤ mass G (dual G S v) := by
  by_contra! small
  obtain ⟨_,even⟩ := mass_even G (dual G S v)
  obtain ⟨W,s,n⟩ := exists_subset_card_eq many
  let row := fun w => neighborsIn G (dual G S v) w
  have rows (w) (a : w ∈ W) : row w ⊆ dual G S v ∧ Independent G (row w) :=
    ⟨filter_subset _ _,(neighbors_independent h.tf (mem_neighbors.mp (s a)).1).subset
      (filter_subset_filter _ sdiff_subset)⟩
  obtain ⟨a,i,b,j,ne,I,m,t,f,d⟩ := p (h.away u) lo hi (by omega) W n row rows
  have miss (z) (k : z ∈ I) : label G S v z ⊆ neighborsIn G S v \ {a,b} := by
    intro w r
    obtain ⟨l,g,e⟩ := mem_label.mp r
    refine mem_sdiff.mpr ⟨mem_neighbors.mpr ⟨l,g⟩,?_⟩
    intro eq
    apply disjoint_left.mp d k
    simp only [mem_insert,mem_singleton] at eq
    rcases eq with rfl|rfl
    · exact mem_union_left _ (mem_neighbors.mpr ⟨m k,e.symm⟩)
    exact mem_union_right _ (mem_neighbors.mpr ⟨m k,e.symm⟩)
  have sub : ({a,b} : Finset V) ⊆ neighborsIn G S v :=
    insert_subset (s i) (singleton_subset_iff.mpr (s j))
  have bound := h.substitute u m f miss
  rw [card_sdiff_of_subset sub,card_pair_eq_two_iff.mpr ne] at bound
  omega

theorem NoSix.floor27 (p : NoSix V) : Floor V 7 27 81 := by
  intro A T h n
  have low (x) (i : x ∈ T) : 2 * cut27 (dual A T x).card ≤ mass A (dual A T x) := by
    have := dual_size (G := A) i
    unfold cut27
    split_ifs with a b
    · have := p.lower h i (by omega) (by omega) (by omega)
      omega
    · have := p.lower h i (by omega) (by omega) (by omega)
      omega
    exact (h.away i).six_cut_floor
  exact h.raise_floor (e := 81) n cut27 low 11 95 (by decide) (by decide) (by decide +kernel)

theorem NoSix.floor29 (p : NoSix V) : Floor V 7 29 102 := by
  intro A T h n
  have low (x) (i : x ∈ T) : 2 * cut29 (dual A T x).card ≤ mass A (dual A T x) := by
    have := dual_size (G := A) i
    unfold cut29
    split
    next a =>
      have := p.lower h i (by omega) (by omega) (by omega)
      omega
    exact (h.away i).six_cut_floor
  exact h.raise_floor (e := 102) n cut29 low 17 84 (by decide) (by decide) (by decide +kernel)

end ActiveCuts

theorem bound_from_six_rows {V : Type*} [Fintype V] (G : SimpleGraph V) (hk : G.CliqueFree 4)
    (n : 63 ≤ Fintype.card V) (h : H13 V) (p : ActiveCuts.NoSix V) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_two_floors G hk n h p.floor27 p.floor29

end Erdos151
