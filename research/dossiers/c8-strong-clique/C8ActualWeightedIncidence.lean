import Mathlib

open scoped BigOperators

namespace C8WeightedIncidence

variable {I U : Type*} [Fintype I] [Fintype U]

theorem weighted_incidence (A T : I → U → Prop)
    [DecidableRel A] [DecidableRel T] (w d : I → ℕ) (Δ : ℕ)
    (column : ∀ u, (Finset.univ.filter fun i => T i u).card ≤
      ∑ i, if A i u then w i else 0)
    (row : ∀ i, (Finset.univ.filter fun u => A i u).card ≤ Δ - d i) :
    (∑ i, (Finset.univ.filter fun u => T i u).card) ≤
      ∑ i, w i * (Δ - d i) := by
  classical
  have flip : (∑ i, (Finset.univ.filter fun u => T i u).card) =
      ∑ u, (Finset.univ.filter fun i => T i u).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [flip]
  calc
    _ ≤ ∑ u, ∑ i, if A i u then w i else 0 :=
      Finset.sum_le_sum fun u _ => column u
    _ = ∑ i, ∑ u, if A i u then w i else 0 := Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      have h : (∑ u, if A i u then w i else 0) =
          (Finset.univ.filter fun u => A i u).card * w i := by
        rw [← Finset.sum_filter]
        simp
      rw [h, mul_comm _ (w i)]
      exact Nat.mul_le_mul_left _ (row i)

theorem extend_bound (w d : I → ℕ) {base Δ a c b : ℕ}
    (hd : ∀ i, d i ≤ base) (hbase : base ≤ Δ) (hw : (∑ i, w i) ≤ a)
    (start : c + (∑ i, w i * (base - d i)) + b ≤ a * base) :
    c + (∑ i, w i * (Δ - d i)) + b ≤ a * Δ := by
  have hs : ∀ i, Δ - d i = (base - d i) + (Δ - base) := fun i => by
    have := hd i
    omega
  simp_rw [hs, Nat.mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  have ht : (∑ i, w i) * (Δ - base) ≤ a * (Δ - base) :=
    Nat.mul_le_mul_right _ hw
  have ha : a * base + a * (Δ - base) = a * Δ := by
    rw [← Nat.mul_add]
    congr 1
    omega
  omega

theorem edge_bound_of_base (A T : I → U → Prop)
    [DecidableRel A] [DecidableRel T] (w d : I → ℕ) {base Δ core total : ℕ}
    (column : ∀ u, (Finset.univ.filter fun i => T i u).card ≤
      ∑ i, if A i u then w i else 0)
    (row : ∀ i, (Finset.univ.filter fun u => A i u).card ≤ Δ - d i)
    (counts : total ≤ core + ∑ i, (Finset.univ.filter fun u => T i u).card)
    (hd : ∀ i, d i ≤ base) (hbase : base ≤ Δ) (hw : (∑ i, w i) ≤ 7)
    (start : core + (∑ i, w i * (base - d i)) + 21 ≤ 7 * base) :
    total ≤ 7 * Δ - 21 := by
  have hi := weighted_incidence A T w d Δ column row
  have he := extend_bound w d hd hbase hw start
  omega

end C8WeightedIncidence

#print axioms C8WeightedIncidence.weighted_incidence
#print axioms C8WeightedIncidence.extend_bound
#print axioms C8WeightedIncidence.edge_bound_of_base


open Finset
open scoped BigOperators

namespace C8ActualIncidence

variable {I V : Type*} [Fintype I] [Fintype V]

abbrev Exterior (c : I ↪ V) := {x : V // x ∉ Set.range c}

noncomputable def interiorEdges (H : SimpleGraph V) [DecidableRel H.Adj]
    (c : I ↪ V) : Finset (Sym2 V) := by
  classical
  exact H.edgeFinset.filter fun e => ∀ x ∈ e, x ∈ Set.range c

theorem total_le (H : SimpleGraph V) [DecidableRel H.Adj]
    (c : I ↪ V) [Fintype (Exterior c)]
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c) :
    H.edgeFinset.card ≤ (interiorEdges H c).card +
      ∑ i, (univ.filter fun u : Exterior c => H.Adj (c i) u.val).card := by
  classical
  let rows (i : I) := univ.filter fun u : Exterior c => H.Adj (c i) u.val
  let Q := (univ : Finset I).sigma rows
  let E : Finset (Sym2 V) := Q.image fun t => s(c t.1,t.2.val)
  have out (i : I) (y : V) (hy : y ∉ Set.range c) (adj : H.Adj (c i) y) :
      s(c i,y) ∈ E := by
    exact mem_image.mpr ⟨⟨i,⟨y,hy⟩⟩, mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _,adj⟩⟩,rfl⟩
  have inne (x y : V) (hx : x ∈ Set.range c) (hy : y ∈ Set.range c)
      (he : s(x,y) ∈ H.edgeFinset) : s(x,y) ∈ interiorEdges H c := by
    apply mem_filter.mpr
    refine ⟨he, ?_⟩
    intro z hz
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact hx
    · exact hy
  have incl : H.edgeFinset ⊆ interiorEdges H c ∪ E := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      have h := H.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)
      rcases cover h with hx | hy
      · by_cases hy : y ∈ Set.range c
        · exact mem_union.mpr (Or.inl (inne x y hx hy he))
        · obtain ⟨i,rfl⟩ := hx
          exact mem_union.mpr (Or.inr (out i y hy h))
      · by_cases hx : x ∈ Set.range c
        · exact mem_union.mpr (Or.inl (inne x y hx hy he))
        · obtain ⟨i,rfl⟩ := hy
          rw [Sym2.eq_swap]
          exact mem_union.mpr (Or.inr (out i x hx h.symm))
  calc
    _ ≤ (interiorEdges H c ∪ E).card := card_le_card incl
    _ ≤ (interiorEdges H c).card + E.card := card_union_le _ _
    _ ≤ (interiorEdges H c).card + Q.card := Nat.add_le_add_left card_image_le _
    _ = _ := by rw [card_sigma]

theorem row_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : I ↪ V) [Fintype (Exterior c)] (i : I) (Δ : ℕ) (cap : G.degree (c i) ≤ Δ) :
    (univ.filter fun u : Exterior c => G.Adj (c i) u.val).card ≤
      Δ - (univ.filter fun j : I => G.Adj (c i) (c j)).card := by
  classical
  let N := G.neighborFinset (c i)
  let doMap : Exterior c ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hout : ((univ.filter fun u : Exterior c => G.Adj (c i) u.val).map doMap) =
      N.filter fun x => x ∉ Set.range c := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, N, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨hu,u.property⟩
    · rintro ⟨hx,ho⟩
      exact ⟨⟨x,ho⟩,hx,rfl⟩
  have hin : ((univ.filter fun j : I => G.Adj (c i) (c j)).map c) =
      N.filter fun x => x ∈ Set.range c := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, N, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨hj,⟨j,rfl⟩⟩
    · rintro ⟨hx,⟨j,rfl⟩⟩
      exact ⟨j,hx,rfl⟩
  have hs := card_filter_add_card_filter_not (s := N) (fun x => x ∈ Set.range c)
  rw [← hin, ← hout, card_map, card_map] at hs
  change _ + _ = G.degree (c i) at hs
  omega

#print axioms total_le
#print axioms row_bound
end C8ActualIncidence

namespace C8ActualIncidence

variable {I V : Type*} [Fintype I] [Fintype V]

theorem edge_bound_of_base (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (c : I ↪ V) [Fintype (Exterior c)] (w : I → ℕ) {base Δ core : ℕ}
    (cap : ∀ i, G.degree (c i) ≤ Δ)
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (interior : (interiorEdges H c).card ≤ core)
    (column : ∀ u : Exterior c, (univ.filter fun i => H.Adj (c i) u.val).card ≤
      ∑ i, if G.Adj (c i) u.val then w i else 0)
    (hd : ∀ i, (univ.filter fun j : I => G.Adj (c i) (c j)).card ≤ base)
    (hbase : base ≤ Δ) (hw : (∑ i, w i) ≤ 7)
    (start : core + (∑ i, w i *
      (base - (univ.filter fun j : I => G.Adj (c i) (c j)).card)) + 21 ≤ 7 * base) :
    H.edgeFinset.card ≤ 7 * Δ - 21 := by
  apply C8WeightedIncidence.edge_bound_of_base
    (fun i (u : Exterior c) => G.Adj (c i) u.val)
    (fun i (u : Exterior c) => H.Adj (c i) u.val)
    w (fun i => (univ.filter fun j : I => G.Adj (c i) (c j)).card)
    column (fun i => row_bound G c i Δ (cap i)) _ hd hbase hw start
  exact (total_le H c cover).trans (Nat.add_le_add_right interior _)

#print axioms edge_bound_of_base
end C8ActualIncidence
