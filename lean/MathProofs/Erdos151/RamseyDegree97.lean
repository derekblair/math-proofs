import MathProofs.Erdos151.RamseyNine97

/-! Minimum degree at least five forces the degree sequence
and the number of high neighbors of every five. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts.Join97
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v : V}

theorem neighbor_sum (h : Thin G S 7) (n : S.card = 25) (budget : mass G S ≤ 128)
    (i : v ∈ S) (d : (neighborsIn G S v).card = 5) : rowsum G S v ≤ 26 := by
  have sz : (dual G S v).card = 19 := by have := dual_size (G := G) i; omega
  have low := FloorCascade.atSix tight_six_floors (h.away i)
  rw [sz] at low
  change 74 ≤ mass G (dual G S v) at low
  by_contra! high
  have := h.mass_split i
  exact block25_19_37.exclude covered19_37 h i d sz (by omega) budget

theorem degree_bound (h : Thin G S 7) (n : S.card = 25) (budget : mass G S ≤ 128)
    (min : ∀ x ∈ S, 5 ≤ (neighborsIn G S x).card) (i : v ∈ S) :
    (neighborsIn G S v).card ≤ 6 := by
  by_contra! high
  have someFive : ∃ x ∈ neighborsIn G S v, (neighborsIn G S x).card = 5 := by
    by_contra! none
    have count (x : V) (j : x ∈ S) :
        5 + (if x ∈ neighborsIn G S v then 1 else 0) ≤ (neighborsIn G S x).card := by
      have := min x j
      split
      · rename_i m
        have := none x m
        omega
      omega
    have eq : S.filter (· ∈ neighborsIn G S v) = neighborsIn G S v :=
      filter_mem_eq_inter |>.trans (inter_eq_right.mpr (filter_subset _ _))
    have t := sum_le_sum count
    rw [sum_add_distrib,← card_filter,eq,sum_const,smul_eq_mul,← mass] at t
    omega
  obtain ⟨x,m,d⟩ := someFive
  obtain ⟨j,e⟩ := mem_neighbors.mp m
  have upper := neighbor_sum h n budget j d
  have mv : v ∈ neighborsIn G S x := mem_neighbors.mpr ⟨i,e.symm⟩
  have t := sum_le_sum (s := (neighborsIn G S x).erase v) fun z u =>
    min z (mem_neighbors.mp (mem_erase.mp u).2).1
  rw [sum_const,smul_eq_mul,card_erase_of_mem mv] at t
  rw [rowsum,← add_sum_erase _ _ mv] at upper
  omega

theorem degrees (h : Thin G S 7) (n : S.card = 25) (budget : mass G S ≤ 128)
    (min : ∀ x ∈ S, 5 ≤ (neighborsIn G S x).card) :
    (S.filter fun x => (neighborsIn G S x).card = 6).card = 3 ∧
    (S.filter fun x => (neighborsIn G S x).card = 5).card = 22 ∧
    ∀ x ∈ S, (neighborsIn G S x).card = 5 →
      ((neighborsIn G S x).filter fun y => (neighborsIn G S y).card = 6).card ≤ 1 := by
  let d := fun x => (neighborsIn G S x).card
  have eq (T : Finset V) (sub : T ⊆ S) :
      (∑ x ∈ T, d x) = T.card * 5 + (T.filter fun x => d x = 6).card ∧
      (T.filter fun x => d x = 5).card + (T.filter fun x => d x = 6).card = T.card := by
    have bounds (x : V) (j : x ∈ T) : 5 ≤ d x ∧ d x ≤ 6 :=
      ⟨min x (sub j),degree_bound h n budget min (sub j)⟩
    have a (x : V) (j : x ∈ T) : d x = 5 + (if d x = 6 then 1 else 0) := by
      have := bounds x j
      split <;> omega
    have b (x : V) (j : x ∈ T) :
        (if d x = 5 then 1 else 0) + (if d x = 6 then 1 else 0) = 1 := by
      have := bounds x j
      split <;> split <;> omega
    have p := sum_congr (s₁ := T) rfl a
    have q := sum_congr (s₁ := T) rfl b
    rw [sum_add_distrib,sum_const,smul_eq_mul,← card_filter] at p
    rw [sum_add_distrib,← card_filter,← card_filter,sum_const,smul_eq_mul,mul_one] at q
    exact ⟨p,q⟩
  obtain ⟨p,q⟩ := eq S (Subset.refl _)
  change mass G S = _ at p
  have := (many38 h n budget).1
  unfold d at p q
  refine ⟨by omega,by omega,?_⟩
  intro x i u
  have t := (eq (neighborsIn G S x) (filter_subset _ _)).1
  change rowsum G S x = _ at t
  unfold d at t
  have := neighbor_sum h n budget i u
  omega

end Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts.Join97
