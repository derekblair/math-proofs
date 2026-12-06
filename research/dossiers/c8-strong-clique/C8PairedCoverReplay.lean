import C8PairedDomainSplit
import C8SingleExteriorDual

namespace C8Skeleton.ContactMask

open Finset Ports
open scoped BigOperators

/-- The finite list provides a concrete cycle witness for every ban entry,
including its exact orientation. -/
theorem split_active_from_codes {k : ℕ} {V : Type*} {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    {g : Graph} {c : Fin (2*k) ↪ V} (len : g.length = 2*k)
    (high : ∀ i : Fin (2*k), adj g i.val (2*k) = false ∧ adj g i.val (2*k+1) = false)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (free : ¬ ∃ z : V, ∃ p : G.Walk z z, p.IsCycle ∧ p.length = 8)
    (bank : List (Finset (Fin (2*k)))) (pivot : Finset (Fin (2*k)))
    (bans : List (Finset (Fin (2*k)) × Nat))
    (covered : ∀ s, ActiveType G H c s → s ∈ bank)
    (checked : bans.all (fun t => decide (t.1 ≠ pivot) &&
      cycleWitness (twoOutsideGraph g (maskList pivot) (maskList t.1) false) t.2) = true) :
    (∀ s, ActiveType G H c s → s ∈ bank.filter (fun t => decide (t ≠ pivot))) ∨
    (∀ s, ActiveType G H c s → s ∈ bank.filter (fun t => decide (t ∉ bans.map Prod.fst))) := by
  apply split_active_types len high amb free bank pivot (bans.map Prod.fst) covered
  intro t ht
  obtain ⟨⟨s,w⟩,hs,rfl⟩ := List.mem_map.mp ht
  have chk := List.all_eq_true.mp checked _ hs
  simp only [Bool.and_eq_true] at chk
  exact ⟨of_decide_eq_true chk.1,w,chk.2⟩

theorem bank_of_paths {k : ℕ} {V : Type*} {G H : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (g : Graph) (c : Fin (2*k) ↪ V) (len : g.length = 2*k)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (zero : OutsideZero (k := k) g)
    (hpair : ∀ i : Fin k, H.Adj (c (pairEnd i false)) (c (pairEnd i true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ z : V, ∃ p : G.Walk z z, p.IsCycle ∧ p.length = 8)
    (Δ : ℕ) (cap : ∀ v, G.degree v ≤ Δ)
    (paths : List (ContactPath k)) (bank : List (Finset (Fin (2*k))))
    (checked : paths.all (fun p => cycleWitness (oneOutsideGraph g p.left p.right) p.cycle) = true)
    (complete : ∀ s ∈ pairedMaskBank g Δ paths, s ∈ bank) :
    ∀ s, ActiveType G H c s → s ∈ bank := by
  intro s act
  obtain ⟨x,off',used,rfl⟩ := act
  exact complete _ (actual_mask_in_bank g c x off' len amb zero hpair sub strong free
    Δ cap paths (fun p hp => List.all_eq_true.mp checked p hp)
    _ (pairedMaskBank_complete g Δ paths) used)

#print axioms split_active_from_codes
#print axioms bank_of_paths
end C8Skeleton.ContactMask
