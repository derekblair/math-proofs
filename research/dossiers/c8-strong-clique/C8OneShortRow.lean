import C8ExteriorRowStock

namespace C8Skeleton.ContactMask

open Ports Finset
open scoped BigOperators
variable {k : ℕ} {V : Type*} {G H : SimpleGraph V}

def shortStock (g : Graph) (Δ : Nat) (allowed : Finset (Fin (2*k)))
    (root i : Fin (2*k)) : Nat :=
  if i = root then 1 else restrictedStock g Δ allowed i

theorem bound_from_one_short_root [Fintype V] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (g : Graph) (c : Fin (2*k) ↪ V) [Fintype (C8ActualIncidence.Exterior c)]
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (hpair : ∀ j : Fin k, H.Adj (c (pairEnd j false)) (c (pairEnd j true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (Δ bound : Nat) (cap : ∀ v, G.degree v ≤ Δ)
    (allowed : Finset (Fin (2*k))) (root : Fin (2*k))
    (used : ∀ i x, (∀ j, x ≠ c j) → H.Adj (c i) x → i ∈ allowed)
    (few : spokeCount H c root ≤ 1)
    (arith : (insideCand (k := k) g).card + (∑ i, shortStock g Δ allowed root i) ≤ bound) :
    H.edgeFinset.card ≤ bound := by
  refine bound_from_stocks g c amb hpair sub strong cover
    (shortStock g Δ allowed root) bound ?_ arith
  intro i
  by_cases h : i = root
  · subst i
    simpa [shortStock] using few
  · by_cases yes : i ∈ allowed
    · simpa only [shortStock, restrictedStock, if_neg h, if_pos yes] using
        (spokeCount_le_budget g c amb sub Δ cap i)
    · have zero := spokeCount_empty c i (fun x off edge => yes (used i x off edge))
      simp [shortStock, restrictedStock, h, yes, zero]

theorem two_spokes_of_count [Fintype V] [DecidableRel H.Adj]
    (c : Fin (2*k) ↪ V) [Fintype (C8ActualIncidence.Exterior c)] (i : Fin (2*k))
    (many : 1 < spokeCount H c i) :
    ∃ x y : V, x ≠ y ∧ (∀ j, x ≠ c j) ∧ (∀ j, y ≠ c j) ∧
      H.Adj (c i) x ∧ H.Adj (c i) y := by
  let S := univ.filter (fun u : C8ActualIncidence.Exterior c => H.Adj (c i) u.val)
  have h : ¬ ∀ x ∈ S, ∀ y ∈ S, x = y := fun all =>
    (not_le_of_gt many) (Finset.card_le_one.mpr all)
  push_neg at h
  obtain ⟨x,hx,y,hy,neq⟩ := h
  exact ⟨x.val,y.val,fun e => neq (Subtype.ext e),fun j e => x.property ⟨j,e.symm⟩,
    fun j e => y.property ⟨j,e.symm⟩,(mem_filter.mp hx).2,(mem_filter.mp hy).2⟩

#print axioms bound_from_one_short_root
#print axioms two_spokes_of_count
end C8Skeleton.ContactMask
