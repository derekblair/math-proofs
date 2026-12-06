module

public import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
K4D10M.Cyc8 — eight distinct vertices around a closed adjacency chain give a Mathlib 8-cycle (native, Neon review pending).
-/

public section

namespace K4D10M
open SimpleGraph

theorem c8_of_eight {V : Type*} (G : SimpleGraph V) (v : Fin 8 → V) (hv : Function.Injective v)
    (h01 : G.Adj (v 0) (v 1)) (h12 : G.Adj (v 1) (v 2)) (h23 : G.Adj (v 2) (v 3)) (h34 : G.Adj (v 3) (v 4))
    (h45 : G.Adj (v 4) (v 5)) (h56 : G.Adj (v 5) (v 6)) (h67 : G.Adj (v 6) (v 7)) (h70 : G.Adj (v 7) (v 0)) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 8 := by
  classical
  refine ⟨v 0, Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h34 (Walk.cons h45 (Walk.cons h56
      (Walk.cons h67 (Walk.cons h70 Walk.nil))))))), ?_, rfl⟩
  rw [Walk.cons_isCycle_iff]
  have hsup : (Walk.cons h12 (Walk.cons h23 (Walk.cons h34 (Walk.cons h45 (Walk.cons h56
      (Walk.cons h67 (Walk.cons h70 (Walk.nil : G.Walk (v 0) (v 0)))))))) ).support
      = [1, 2, 3, 4, 5, 6, 7, 0].map v := by simp
  have hed : (Walk.cons h12 (Walk.cons h23 (Walk.cons h34 (Walk.cons h45 (Walk.cons h56
      (Walk.cons h67 (Walk.cons h70 (Walk.nil : G.Walk (v 0) (v 0)))))))) ).edges
      = [s(1, 2), s(2, 3), s(3, 4), s(4, 5), s(5, 6), s(6, 7), s((7 : Fin 8), 0)].map (Sym2.map v) := by simp
  refine ⟨?_, ?_⟩
  · rw [Walk.isPath_def, hsup]
    exact List.Nodup.map hv (by decide)
  · rw [hed]
    intro hmem
    obtain ⟨e, he, hev⟩ := List.mem_map.mp hmem
    have : e = s((0 : Fin 8), 1) := Sym2.map.injective hv (by simpa using hev)
    subst this
    revert he; decide

end K4D10M
