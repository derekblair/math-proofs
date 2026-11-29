import C8RegularPairedData

namespace C8Skeleton.ContactMask
open Finset Ports
set_option maxHeartbeats 2500000

/-- A finite boolean case table may route each exceptional cap to its own
checked theorem. A flag at cap eight or nine discharges all larger caps. -/
theorem dispatch_four_chart {V : Type} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (c : Fin 8 ↪ V) (r : PairedRowData) (ok : regularRowCheck r = true)
    (amb : ∀ i j : Fin 8, adj r.chart i.val j.val = true ↔ G.Adj (c i) (c j))
    (hpair : ∀ i : Fin 4, H.Adj (c (pairEnd i false)) (c (pairEnd i true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (maximum : ∀ N : Finset (V × V), C8MaxMatching.IsMatching H.Adj N → N.card ≤ 4)
    (free : ¬ ∃ z : V, ∃ p : G.Walk z z, p.IsCycle ∧ p.length = 8)
    (Δ : ℕ) (lo : 6 ≤ Δ) (cap : ∀ v, G.degree v ≤ Δ)
    (case6 : Δ = 6 → r.do6 = false → H.edgeFinset.card ≤ 23)
    (case7 : Δ = 7 → r.do7 = false → H.edgeFinset.card ≤ 28)
    (case8 : Δ = 8 → r.do8 = false → H.edgeFinset.card ≤ 35)
    (tail : r.do8 = true ∨ r.do9 = true) :
    H.edgeFinset.card ≤ if Δ=6 then 23 else 7*Δ-21 := by
  have regular := check_to_scope r ok G H c amb hpair sub strong maximum free Δ lo cap
  by_cases d6 : Δ = 6
  · cases h : r.do6
    · simpa only [if_pos d6] using case6 d6 h
    · exact regular (Or.inl ⟨d6,h⟩)
  by_cases d7 : Δ = 7
  · cases h : r.do7
    · simpa [d7] using case7 d7 h
    · exact regular (Or.inr (Or.inl ⟨d7,h⟩))
  by_cases d8 : Δ = 8
  · cases h : r.do8
    · simpa [d8] using case8 d8 h
    · exact regular (Or.inr (Or.inr (Or.inl ⟨by omega,h⟩)))
  rcases tail with h | h
  · exact regular (Or.inr (Or.inr (Or.inl ⟨by omega,h⟩)))
  · exact regular (Or.inr (Or.inr (Or.inr ⟨by omega,h⟩)))

#print axioms dispatch_four_chart
/-- A chart containing an ambient row above today's cap cannot occur.
No negative search result or generator flag is trusted for this route. -/
theorem four_scope_infeasible {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : Fin 8 ↪ V) (g : Graph)
    (amb : ∀ i j : Fin 8, adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (Δ : ℕ) (cap : ∀ v, G.degree v ≤ Δ)
    (tooHigh : ∃ i : Fin 8, Δ < rowCount (k := 4) g i) : False := by
  obtain ⟨i, hi⟩ := tooHigh
  exact regular_row_too_large G c g amb Δ i hi cap

/-- An unchecked regular flag can only be discharged by genuine geometric
infeasibility, or by an upper bound for the corresponding exceptional scope. -/
theorem four_scope_resolve {V : Type} [Fintype V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (c : Fin 8 ↪ V) (g : Graph)
    (amb : ∀ i j : Fin 8, adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (Δ target : ℕ) (cap : ∀ v, G.degree v ≤ Δ)
    (tag : (∃ i : Fin 8, Δ < rowCount (k := 4) g i) ∨
      H.edgeFinset.card ≤ target) : H.edgeFinset.card ≤ target := by
  exact tag.elim (fun h => (four_scope_infeasible G c g amb Δ cap h).elim) id

#print axioms four_scope_resolve

/-- Both the numeric check and the graph identification must hold for the
same row. The caller may use a fast lookup, but need not trust its key. -/
theorem regular_row_from_chart (rs : List PairedRowData)
    (hs : rs.all regularRowCheck = true) (g : Graph)
    (key : g ∈ rs.map PairedRowData.chart) :
    ∃ r ∈ rs, regularRowCheck r = true ∧ r.chart = g := by
  obtain ⟨r, hr, same⟩ := List.mem_map.mp key
  exact ⟨r, hr, List.all_eq_true.mp hs r hr, same⟩

#print axioms regular_row_from_chart
end C8Skeleton.ContactMask
