import C8PairedStockGrowth

namespace C8Skeleton.ContactMask
open Finset Ports

/-- A certificate for the three base caps; the cap-eight case propagates
through all larger caps if the support row degrees are below eight. -/
def regularPaired (g : Graph) (paths : List (ContactPath 4)) (Δ : ℕ) : Prop :=
  pairedTotal g Δ (pairedMaskBank g Δ paths) ≤ (if Δ=6 then 23 else 7*Δ-21)

instance (g : Graph) (paths : List (ContactPath 4)) (Δ : ℕ) :
    Decidable (regularPaired g paths Δ) := by
  unfold regularPaired
  infer_instance

theorem regular_scope_upper {V : Type} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (c : Fin 8 ↪ V)
    (g : Graph) (paths : List (ContactPath 4))
    (len : g.length = 8) (zero : OutsideZero (k := 4) g)
    (rows : ∀ i : Fin 8, rowCount (k := 4) g i < 8)
    (amb : ∀ i j : Fin 8, adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (hpair : ∀ i : Fin 4, H.Adj (c (pairEnd i false)) (c (pairEnd i true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (maximum : ∀ N : Finset (V × V), C8MaxMatching.IsMatching H.Adj N → N.card ≤ 4)
    (free : ¬ ∃ z : V, ∃ p : G.Walk z z, p.IsCycle ∧ p.length = 8)
    (sound : paths.all (fun p => cycleWitness (oneOutsideGraph g p.left p.right) p.cycle) = true)
    (Δ : ℕ) (lo : 6 ≤ Δ) (cap : ∀ v, G.degree v ≤ Δ)
    (chk : regularPaired g paths (min Δ 8)) :
    H.edgeFinset.card ≤ if Δ=6 then 23 else 7*Δ-21 := by
  apply graph_admitted_pair_stocks (k := 4) g c amb len zero hpair sub strong maximum free
    Δ _ cap paths (fun p hp => List.all_eq_true.mp sound p hp)
  change regularPaired g paths Δ
  by_cases h : Δ ≤ 8
  · simpa only [min_eq_left h] using chk
  · have h' : 8 ≤ Δ := by omega
    rw [min_eq_right h'] at chk
    have base : pairedTotal g 8 (pairedMaskBank g 8 paths) ≤ 35 := chk
    unfold regularPaired
    simpa only [if_neg (by omega : Δ ≠ 6)] using cap_four_stable_stock g Δ h' rows paths base

theorem regular_row_too_large {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : Fin 8 ↪ V)
    (g : Graph) (amb : ∀ i j : Fin 8, adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (Δ : ℕ) (i : Fin 8) (hi : Δ < rowCount (k := 4) g i)
    (cap : ∀ v, G.degree v ≤ Δ) : False := by
  classical
  let S := univ.filter fun j : Fin 8 => G.Adj (c i) (c j)
  have le : S.map c ⊆ G.neighborFinset (c i) := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hy
    exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp hj).2
  have stock := card_le_card le
  rw [card_map, SimpleGraph.card_neighborFinset_eq_degree] at stock
  have rc : S.card = rowCount (k := 4) g i := rowCount_chart (k := 4) c amb i
  have bound := cap (c i)
  omega

#print axioms regular_scope_upper
#print axioms regular_row_too_large
end C8Skeleton.ContactMask
