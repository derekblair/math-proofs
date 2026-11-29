import C8MatchingFourDispatch

namespace C8Skeleton.ContactMask
open Finset Ports
set_option maxHeartbeats 2500000

structure FourExceptions where
  six : List Graph
  seven : List Graph
  eight : List Graph

/-- A scope may be closed numerically, have a row above its cap, or be
on the list of exceptional graphs whose theorems are proved separately. -/
def scopeRouted (g : Graph) (d : Nat) (excepts : List Graph) : Bool :=
  decide ((∃ i : Fin 8, d < rowCount (k := 4) g i) ∨ g ∈ excepts)

def fourRowRouted (b : FourExceptions) (r : PairedRowData) : Bool :=
  ((r.do6 || scopeRouted r.chart 6 b.six) &&
   (r.do7 || scopeRouted r.chart 7 b.seven) &&
   (r.do8 || scopeRouted r.chart 8 b.eight)) &&
  (r.do8 || r.do9)

theorem fourRowRouted_sound (b : FourExceptions) (r : PairedRowData)
    (ok : fourRowRouted b r = true)
    {V : Type} [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (c : Fin 8 ↪ V)
    (arith : regularRowCheck r = true)
    (amb : ∀ i j : Fin 8, adj r.chart i.val j.val = true ↔ G.Adj (c i) (c j))
    (pair : ∀ i : Fin 4, H.Adj (c (pairEnd i false)) (c (pairEnd i true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (maximum : ∀ N : Finset (V × V), C8MaxMatching.IsMatching H.Adj N → N.card ≤ 4)
    (free : ¬ ∃ z : V, ∃ p : G.Walk z z, p.IsCycle ∧ p.length = 8)
    (Δ : ℕ) (lo : 6 ≤ Δ) (cap : ∀ v, G.degree v ≤ Δ)
    (special6 : r.chart ∈ b.six → Δ = 6 → H.edgeFinset.card ≤ 23)
    (special7 : r.chart ∈ b.seven → Δ = 7 → H.edgeFinset.card ≤ 28)
    (special8 : r.chart ∈ b.eight → Δ = 8 → H.edgeFinset.card ≤ 35) :
    H.edgeFinset.card ≤ if Δ=6 then 23 else 7*Δ-21 := by
  simp only [fourRowRouted, Bool.and_eq_true, Bool.or_eq_true] at ok
  obtain ⟨⟨⟨r6,r7⟩,r8⟩,tail⟩ := ok
  refine dispatch_four_chart G H c r arith amb pair sub strong maximum free Δ lo cap ?_ ?_ ?_ tail
  · intro d flag
    rcases r6 with hit | hit
    · simp [flag] at hit
    · have h : (∃ i : Fin 8, 6 < rowCount (k := 4) r.chart i) ∨
          r.chart ∈ b.six := by simpa only [scopeRouted, decide_eq_true_eq] using hit
      rcases h with overCap | key
      · exact (four_scope_infeasible G c r.chart amb Δ cap (by simpa [d] using overCap)).elim
      · exact special6 key d
  · intro d flag
    rcases r7 with hit | hit
    · simp [flag] at hit
    · have h : (∃ i : Fin 8, 7 < rowCount (k := 4) r.chart i) ∨
          r.chart ∈ b.seven := by simpa only [scopeRouted, decide_eq_true_eq] using hit
      rcases h with overCap | key
      · exact (four_scope_infeasible G c r.chart amb Δ cap (by simpa [d] using overCap)).elim
      · exact special7 key d
  · intro d flag
    rcases r8 with hit | hit
    · simp [flag] at hit
    · have h : (∃ i : Fin 8, 8 < rowCount (k := 4) r.chart i) ∨
          r.chart ∈ b.eight := by simpa only [scopeRouted, decide_eq_true_eq] using hit
      rcases h with overCap | key
      · exact (four_scope_infeasible G c r.chart amb Δ cap (by simpa [d] using overCap)).elim
      · exact special8 key d

#print axioms fourRowRouted_sound
end C8Skeleton.ContactMask
