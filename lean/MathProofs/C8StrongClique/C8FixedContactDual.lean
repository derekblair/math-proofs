import MathProofs.C8StrongClique.C8CapContactTypes
import MathProofs.C8StrongClique.C8SingletonCharge

namespace C8Skeleton.ContactMask

open Finset
open Ports
open scoped BigOperators

variable {k : ℕ} {V : Type*} {G H : SimpleGraph V}

theorem bound_from_contact_dual [Fintype V] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (g : Graph) (c : Fin (2*k) ↪ V)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (hpair : ∀ j : Fin k, H.Adj (c (pairEnd j false)) (c (pairEnd j true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (Δ bound : Nat) (cap : ∀ v, G.degree v ≤ Δ)
    (bank : List (Finset (Fin (2*k))))
    (actual : ∀ x, (∀ i, x ≠ c i) → (contacts H c x).Nonempty → contacts G c x ∈ bank)
    (w : Fin (2*k) → Nat)
    (columns : ∀ s ∈ bank, (potential g s).card ≤ ∑ i, if i ∈ s then w i else 0)
    (arith : (insideCand (k := k) g).card + (∑ i, w i * (Δ - rowCount g i)) ≤ bound) :
    H.edgeFinset.card ≤ bound := by
  classical
  letI : Fintype (C8ActualIncidence.Exterior c) := Fintype.ofFinite _
  have int := interior_le_insideCand c amb hpair strong sub
  refine C8ActualIncidence.edge_bound_with_charge G H c w
    (Δ := Δ) (core := (insideCand (k := k) g).card) (goal := bound)
    (fun _ => ()) (fun _ => 0) (fun _ _ _ h => (h rfl).elim)
    (fun i => cap (c i)) cover int ?_ ?_
  · intro u
    let x := u.val
    have off (i : Fin (2*k)) : x ≠ c i := fun e => u.property ⟨i,e.symm⟩
    change (contacts H c x).card ≤ (∑ i, if G.Adj (c i) x then w i else 0) + 0
    rw [Nat.add_zero]
    by_cases use : (contacts H c x).Nonempty
    · have le := card_le_card (actual_subset_potential g c x off amb hpair sub strong)
      have col := columns _ (actual x off use)
      exact le.trans (by simpa only [mem_contacts] using col)
    · have h : contacts H c x = ∅ := not_nonempty_iff_eq_empty.mp use
      simp [h]
  · simpa only [rowCount_chart c amb, Finset.sum_const_zero, Nat.add_zero] using arith

end C8Skeleton.ContactMask
