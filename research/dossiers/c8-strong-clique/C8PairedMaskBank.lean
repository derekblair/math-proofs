import C8GraphPairedStocks

namespace C8Skeleton.ContactMask
open Ports Finset
open scoped BigOperators

def pairedMaskBank {k : ℕ} (g : Graph) (Δ : Nat)
    (paths : List (ContactPath k)) : List (Finset (Fin (2*k))) :=
  ((List.finRange (2*k)).sublists.map List.toFinset).filter fun s =>
    decide (maskPossible g Δ paths s ∧ (potential g s).Nonempty)

theorem pairedMaskBank_complete {k : ℕ} (g : Graph) (Δ : Nat)
    (paths : List (ContactPath k)) (s : Finset (Fin (2*k)))
    (p : maskPossible g Δ paths s) (n : (potential g s).Nonempty) :
    s ∈ pairedMaskBank g Δ paths := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨maskList s, ?_, ?_⟩, decide_eq_true ⟨p,n⟩⟩
  · exact List.mem_sublists.mpr List.filter_sublist
  · ext i
    exact List.mem_toFinset.trans (mem_maskList s i)

theorem graph_admitted_pair_stocks {k : ℕ} {V : Type} {G H : SimpleGraph V}
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (g : Graph) (c : Fin (2*k) ↪ V)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (len : g.length = 2*k) (zero : OutsideZero (k := k) g)
    (hpair : ∀ q : Fin k, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (maximum : ∀ N : Finset (V × V), C8MaxMatching.IsMatching H.Adj N → N.card ≤ k)
    (free : ¬ ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 8)
    (Δ bound : ℕ) (cap : ∀ x, G.degree x ≤ Δ)
    (paths : List (ContactPath k))
    (sound : ∀ p ∈ paths, cycleWitness (oneOutsideGraph g p.left p.right) p.cycle = true)
    (arithmetic : (insideCand (k := k) g).card +
      (∑ q : Fin k, max (pairRoom g Δ (pairedMaskBank g Δ paths) (pairEnd q false))
        (max (pairRoom g Δ (pairedMaskBank g Δ paths) (pairEnd q true))
          (pairCross g (pairedMaskBank g Δ paths) q))) ≤ bound) :
    H.edgeFinset.card ≤ bound :=
  graph_pair_stock_of_maximum g c amb hpair sub strong maximum Δ bound cap
    (pairedMaskBank g Δ paths)
    (fun x off used => actual_mask_in_bank g c x off len amb zero hpair sub strong
      free Δ cap paths sound _ (pairedMaskBank_complete g Δ paths) used)
    arithmetic

#print axioms graph_admitted_pair_stocks
end C8Skeleton.ContactMask
