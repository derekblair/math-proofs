import C8CapContactTypes

namespace C8Skeleton.ContactMask

open Finset
open Ports
variable {k : ℕ} {V : Type*} {G H : SimpleGraph V}

def capBank (g : Graph) (Δ : Nat) (bigBank : List (Finset (Fin (2*k)))) : List (Finset (Fin (2*k))) :=
  bigBank.filter (fun s => decide (s.card ≤ Δ ∧ ∀ i ∈ s, rowCount g i < Δ))

/-- Check all masks just once at the largest cap. Smaller caps use a
computable filter with actual degree bounds, not a new powerset census. -/
theorem actual_mask_in_cap_bank [Fintype V] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (g : Graph) (c : Fin (2*k) ↪ V) (x : V) (off : ∀ i, x ≠ c i)
    (len : g.length = 2*k)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (zero : OutsideZero (k := k) g)
    (hpair : ∀ j : Fin k, H.Adj (c (pairEnd j false)) (c (pairEnd j true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 8)
    (Δ largest : Nat) (le : Δ ≤ largest) (cap : ∀ v, G.degree v ≤ Δ)
    (paths : List (ContactPath k))
    (sound : ∀ p ∈ paths, cycleWitness (oneOutsideGraph g p.left p.right) p.cycle = true)
    (bigBank : List (Finset (Fin (2*k))))
    (complete : ∀ s, maskPossible g largest paths s → (potential g s).Nonempty → s ∈ bigBank)
    (used : (contacts H c x).Nonempty) :
    contacts G c x ∈ capBank g Δ bigBank := by
  have small := actual_mask_possible g c x off len amb zero free Δ cap paths sound
  apply List.mem_filter.mpr
  exact ⟨actual_mask_in_bank g c x off len amb zero hpair sub strong free
    largest (fun i => (cap i).trans le) paths sound bigBank complete used,
    decide_eq_true ⟨small.1,small.2.1⟩⟩

#print axioms actual_mask_in_cap_bank
end C8Skeleton.ContactMask
