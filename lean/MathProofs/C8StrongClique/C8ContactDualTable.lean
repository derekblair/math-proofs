import MathProofs.C8StrongClique.C8LargeContactBank
import MathProofs.C8StrongClique.C8FixedContactDual

namespace C8Skeleton.ContactMask

open Ports
open scoped BigOperators
variable {k : ℕ} {V : Type*} {G H : SimpleGraph V}

def capTarget (Δ : Nat) : Nat := if Δ = 6 then 23 else 7*Δ-21

structure DualRow where
  cap : Nat
  weight : Nat
  bonus : Nat
  deriving DecidableEq

def DualRow.weights (r : DualRow) (i : Fin (2*k)) : Nat :=
  weightAt (k := k) r.weight i + weightAt (k := k) r.bonus i

def DualRow.check (g : Graph) (bigBank : List (Finset (Fin (2*k)))) (r : DualRow) : Bool :=
  decide (r.cap ≤ 17) &&
  (capBank g r.cap bigBank).all (fun s => decide (
    (potential g s).card ≤ ∑ i, if i ∈ s then r.weights (k := k) i else 0)) &&
  decide ((insideCand (k := k) g).card +
    (∑ i : Fin (2*k), r.weights (k := k) i * (r.cap - rowCount g i)) ≤ capTarget r.cap)

theorem cap_table_bound [Fintype V] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (g : Graph) (c : Fin (2*k) ↪ V) (len : g.length = 2*k)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (zero : OutsideZero (k := k) g)
    (hpair : ∀ j : Fin k, H.Adj (c (pairEnd j false)) (c (pairEnd j true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (free : ¬ ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 8)
    (paths : List (ContactPath k))
    (sound : ∀ p ∈ paths, cycleWitness (oneOutsideGraph g p.left p.right) p.cycle = true)
    (bank : List (Finset (Fin (2*k))))
    (complete : ∀ s, maskPossible g 17 paths s → (potential g s).Nonempty → s ∈ bank)
    (r : DualRow) (rd : ∀ v, G.degree v ≤ r.cap)
    (test : r.check g bank = true) :
    H.edgeFinset.card ≤ capTarget r.cap := by
  simp only [DualRow.check, Bool.and_eq_true] at test
  obtain ⟨⟨cap17,cols⟩,arith⟩ := test
  refine bound_from_contact_dual (k := k) g c amb hpair sub strong cover
    r.cap (capTarget r.cap) rd (capBank g r.cap bank) ?_ (r.weights (k := k)) ?_ (of_decide_eq_true arith)
  · intro x off used
    exact actual_mask_in_cap_bank g c x off len amb zero hpair sub strong free r.cap 17
      (of_decide_eq_true cap17) rd paths sound bank complete used
  · intro s hs
    exact of_decide_eq_true (List.all_eq_true.mp cols s hs)

end C8Skeleton.ContactMask
