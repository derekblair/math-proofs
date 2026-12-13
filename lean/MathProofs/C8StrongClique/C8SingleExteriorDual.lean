import MathProofs.C8StrongClique.C8FixedContactDual
import MathProofs.C8StrongClique.C8PairContactCut

namespace C8Skeleton.ContactMask

open Finset
open Ports
open scoped BigOperators
variable {k : ℕ} {V : Type*} {G H : SimpleGraph V}

/-- A finite weight certificate with a possible deficit at only one exterior
vertex. Unlike per-type stock, this counts a single deficit over all types. -/
theorem bound_from_one_exception [Fintype V] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (g : Graph) (c : Fin (2*k) ↪ V)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (hpair : ∀ j : Fin k, H.Adj (c (pairEnd j false)) (c (pairEnd j true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (Δ bound slack : Nat) (cap : ∀ v, G.degree v ≤ Δ)
    (bank flagged : List (Finset (Fin (2*k))))
    (actual : ∀ x, (∀ i, x ≠ c i) → (contacts H c x).Nonempty → contacts G c x ∈ bank)
    (atMostOne : ∀ x y, (∀ i, x ≠ c i) → (∀ i, y ≠ c i) →
      contacts G c x ∈ flagged → contacts G c y ∈ flagged → x = y)
    (w : Fin (2*k) → Nat)
    (columns : ∀ s ∈ bank, (potential g s).card ≤
      (∑ i, if i ∈ s then w i else 0) + (if s ∈ flagged then slack else 0))
    (arith : (insideCand (k := k) g).card + (∑ i, w i * (Δ - rowCount g i)) + slack ≤ bound) :
    H.edgeFinset.card ≤ bound := by
  classical
  letI : Fintype (C8ActualIncidence.Exterior c) := Fintype.ofFinite _
  let ty (u : C8ActualIncidence.Exterior c) : Bool := decide (contacts G c u.val ∈ flagged)
  let charge (b : Bool) : Nat := if b then slack else 0
  have off (u : C8ActualIncidence.Exterior c) (i : Fin (2*k)) : u.val ≠ c i :=
    fun e => u.property ⟨i,e.symm⟩
  have int := interior_le_insideCand c amb hpair strong sub
  refine C8ActualIncidence.edge_bound_with_charge G H c w
    (Δ := Δ) (core := (insideCand (k := k) g).card) (goal := bound)
    ty charge ?_ (fun i => cap (c i)) cover int ?_ ?_
  · intro u v same nonzero
    have t : ty u = true := by
      cases e : ty u
      · simp [charge,e] at nonzero
      · rfl
    refine Subtype.ext (atMostOne u.val v.val (off u) (off v) ?_ ?_)
    · exact of_decide_eq_true t
    · exact of_decide_eq_true (same.symm.trans t)
  · intro u
    change (contacts H c u.val).card ≤
      (∑ i, if G.Adj (c i) u.val then w i else 0) + charge (ty u)
    by_cases used : (contacts H c u.val).Nonempty
    · have le := card_le_card (actual_subset_potential g c u.val (off u) amb hpair sub strong)
      have col := columns _ (actual u.val (off u) used)
      exact le.trans (by simpa [ty,charge,mem_contacts] using col)
    · have h : contacts H c u.val = ∅ := not_nonempty_iff_eq_empty.mp used
      simp [h]
  · rw [Fintype.sum_bool]
    simpa only [rowCount_chart c amb, charge, Bool.false_eq_true, if_false, if_true,
      Bool.true_eq, Nat.zero_add, Nat.add_zero] using arith

end C8Skeleton.ContactMask
