import C8RegularPairedScopes
import C8PairedStockAnchor

namespace C8Skeleton.ContactMask
open Ports Finset
set_option maxHeartbeats 0
set_option maxRecDepth 30000

structure PairedRowData where
  chart : Graph
  paths : List (ContactPath 4)
  do6 : Bool
  do7 : Bool
  do8 : Bool
  do9 : Bool

def regularRowCheck (row : PairedRowData) : Bool :=
  ((decide (row.chart.length = 8) && decide (OutsideZero (k := 4) row.chart)) &&
    decide (∀ i : Fin 8, rowCount (k := 4) row.chart i < 8)) &&
  (row.paths.all (fun p => cycleWitness (oneOutsideGraph row.chart p.left p.right) p.cycle)) &&
  (!row.do6 || decide (regularPaired row.chart row.paths 6)) &&
  (!row.do7 || decide (regularPaired row.chart row.paths 7)) &&
  (!row.do8 || decide (regularPaired row.chart row.paths 8)) &&
  (!row.do9 || decide (regularPaired row.chart row.paths 9))

theorem regularRowCheck_unpack (r : PairedRowData) (ok : regularRowCheck r = true) :
    r.chart.length = 8 ∧ OutsideZero (k := 4) r.chart ∧
    (∀ i : Fin 8, rowCount (k := 4) r.chart i < 8) ∧
    r.paths.all (fun p => cycleWitness (oneOutsideGraph r.chart p.left p.right) p.cycle) = true ∧
    (r.do6 = true → regularPaired r.chart r.paths 6) ∧
    (r.do7 = true → regularPaired r.chart r.paths 7) ∧
    (r.do8 = true → regularPaired r.chart r.paths 8) ∧
    (r.do9 = true → regularPaired r.chart r.paths 9) := by
  simp only [regularRowCheck, Bool.and_eq_true, decide_eq_true_eq] at ok
  rcases ok with ⟨⟨⟨⟨⟨⟨⟨len,zero⟩,rows⟩,snd⟩,s6⟩,s7⟩,s8⟩,s9⟩
  refine ⟨len,zero,rows,snd,?_,?_,?_,?_⟩
  all_goals
    intro h
    first
    | simpa [h] using s6
    | simpa [h] using s7
    | simpa [h] using s8
    | simpa [h] using s9

theorem check_to_scope (r : PairedRowData) (ok : regularRowCheck r = true)
    {V : Type} [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (c : Fin 8 ↪ V)
    (amb : ∀ i j : Fin 8, adj r.chart i.val j.val = true ↔ G.Adj (c i) (c j))
    (hpair : ∀ i : Fin 4, H.Adj (c (pairEnd i false)) (c (pairEnd i true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (maximum : ∀ N : Finset (V × V), C8MaxMatching.IsMatching H.Adj N → N.card ≤ 4)
    (free : ¬ ∃ z : V, ∃ p : G.Walk z z, p.IsCycle ∧ p.length = 8)
    (Δ : ℕ) (lo : 6 ≤ Δ) (cap : ∀ v, G.degree v ≤ Δ)
    (routed : (Δ=6 ∧ r.do6 = true) ∨ (Δ=7 ∧ r.do7 = true) ∨
       (8≤Δ ∧ r.do8 = true) ∨ (9≤Δ ∧ r.do9 = true)) :
    H.edgeFinset.card ≤ if Δ=6 then 23 else 7*Δ-21 := by
  obtain ⟨len,zero,rows,snd,a6,a7,a8,a9⟩ := regularRowCheck_unpack r ok
  rcases routed with ⟨d,h⟩ | ⟨d,h⟩ | ⟨d,h⟩ | ⟨d,h⟩
  · apply regular_scope_upper G H c r.chart r.paths len zero rows amb hpair sub strong maximum free snd Δ lo cap
    simpa [d] using a6 h
  · apply regular_scope_upper G H c r.chart r.paths len zero rows amb hpair sub strong maximum free snd Δ lo cap
    simpa [d] using a7 h
  · apply regular_scope_upper G H c r.chart r.paths len zero rows amb hpair sub strong maximum free snd Δ lo cap
    rw [min_eq_right d]
    exact a8 h
  · apply graph_admitted_pair_stocks (k := 4) r.chart c amb len zero hpair sub strong maximum free
      Δ _ cap r.paths (fun p hp => List.all_eq_true.mp snd p hp)
    have _ := a9 h
    have base : pairedTotal r.chart 9 (pairedMaskBank r.chart 9 r.paths) ≤ 7*9-21 := a9 h
    change pairedTotal r.chart Δ (pairedMaskBank r.chart Δ r.paths) ≤ _
    simpa only [if_neg (by omega : Δ ≠ 6)] using
      cap_four_stock_from_anchor r.chart 9 Δ (by decide) d rows r.paths base

#print axioms check_to_scope
end C8Skeleton.ContactMask
