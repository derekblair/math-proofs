import C8ActualWeightedIncidence

namespace C8WeightedIncidence

open Finset
open scoped BigOperators

theorem singleton_charge {U F : Type*} [Fintype U] [Fintype F]
    (ty : U → F) (charge : F → ℕ)
    (unique : ∀ u v, ty u = ty v → charge (ty u) ≠ 0 → u = v) :
    (∑ u, charge (ty u)) ≤ ∑ f, charge f := by
  classical
  let P := (univ : Finset U).filter fun u => charge (ty u) ≠ 0
  have hs : (∑ u ∈ P, charge (ty u)) = ∑ u, charge (ty u) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro u _
    by_cases h : charge (ty u) = 0 <;> simp [h]
  have he : (∑ f ∈ P.image ty, charge f) = ∑ u ∈ P, charge (ty u) := by
    apply sum_image
    intro u hu v hv eq
    exact unique u v eq (mem_filter.mp hu).2
  calc
    _ = ∑ f ∈ P.image ty, charge f := hs.symm.trans he.symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

theorem weighted_incidence_with_charge {I U F : Type*} [Fintype I] [Fintype U] [Fintype F]
    (A T : I → U → Prop) [DecidableRel A] [DecidableRel T]
    (w d : I → ℕ) (Δ : ℕ) (ty : U → F) (charge : F → ℕ)
    (unique : ∀ u v, ty u = ty v → charge (ty u) ≠ 0 → u = v)
    (column : ∀ u, (univ.filter fun i => T i u).card ≤
      (∑ i, if A i u then w i else 0) + charge (ty u))
    (row : ∀ i, (univ.filter fun u => A i u).card ≤ Δ - d i) :
    (∑ i, (univ.filter fun u => T i u).card) ≤
      (∑ i, w i * (Δ - d i)) + ∑ f, charge f := by
  classical
  have flip : (∑ i, (univ.filter fun u => T i u).card) =
      ∑ u, (univ.filter fun i => T i u).card := by
    simp only [card_filter]
    exact sum_comm
  have rows : (∑ u, ∑ i, if A i u then w i else 0) ≤ ∑ i, w i * (Δ - d i) := by
    rw [sum_comm]
    apply sum_le_sum
    intro i _
    have h : (∑ u, if A i u then w i else 0) =
        (univ.filter fun u => A i u).card * w i := by
      rw [← sum_filter]
      simp
    rw [h, mul_comm _ (w i)]
    exact Nat.mul_le_mul_left _ (row i)
  rw [flip]
  refine (sum_le_sum fun u _ => column u).trans ?_
  rw [sum_add_distrib]
  exact Nat.add_le_add rows (singleton_charge ty charge unique)

#print axioms singleton_charge
#print axioms weighted_incidence_with_charge
end C8WeightedIncidence

namespace C8ActualIncidence

open Finset
open scoped BigOperators

theorem edge_bound_with_charge {I V F : Type*} [Fintype I] [Fintype V] [Fintype F]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (c : I ↪ V) [Fintype (Exterior c)] (w : I → ℕ) {Δ core goal : ℕ}
    (ty : Exterior c → F) (charge : F → ℕ)
    (unique : ∀ u v, ty u = ty v → charge (ty u) ≠ 0 → u = v)
    (cap : ∀ i, G.degree (c i) ≤ Δ)
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (interior : (interiorEdges H c).card ≤ core)
    (column : ∀ u : Exterior c, (univ.filter fun i => H.Adj (c i) u.val).card ≤
      (∑ i, if G.Adj (c i) u.val then w i else 0) + charge (ty u))
    (arithmetic : core + (∑ i, w i *
      (Δ - (univ.filter fun j : I => G.Adj (c i) (c j)).card)) +
        (∑ f, charge f) ≤ goal) : H.edgeFinset.card ≤ goal := by
  have hw := C8WeightedIncidence.weighted_incidence_with_charge
    (fun i (u : Exterior c) => G.Adj (c i) u.val)
    (fun i (u : Exterior c) => H.Adj (c i) u.val)
    w (fun i => (univ.filter fun j : I => G.Adj (c i) (c j)).card)
    Δ ty charge unique column (fun i => row_bound G c i Δ (cap i))
  have ht := total_le H c cover
  omega

#print axioms edge_bound_with_charge
end C8ActualIncidence
