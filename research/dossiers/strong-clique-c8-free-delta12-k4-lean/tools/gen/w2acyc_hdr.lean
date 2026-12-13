module

public import K4D12.Cell43

/-!
  `K4D12.W2aCyc`: the `C₈` of the W2-a case (`PROOF_K4D12.md` §4): `z` with three neighbours
  `w₁, w₂, w₃`, each adjacent to `≥ 3` vertices of a `K₄` `Q` not adjacent to `z`, gives the
  cycle `z w₁ q_a q_b q_c w₂ q_d w₃`. The choice of `a, b, c, d` is `pick4` (case tree from
  `tools/gen_pick4.py`, 111 leaves, `decide` only on concrete `Fin 4` data).
  Native, Neon review pending.
-/

namespace K4D12

open SimpleGraph KGen KGLow

@[expose] public section

/-- An 8-vertex closed walk on distinct vertices is a `C₈`. -/
theorem c8_of_vertices {V : Type*} {G : SimpleGraph V} (hC8 : IsC2kFree G 4)
    {x0 x1 x2 x3 x4 x5 x6 x7 : V} (hnd : [x0, x1, x2, x3, x4, x5, x6, x7].Nodup)
    (h01 : G.Adj x0 x1) (h12 : G.Adj x1 x2) (h23 : G.Adj x2 x3) (h34 : G.Adj x3 x4)
    (h45 : G.Adj x4 x5) (h56 : G.Adj x5 x6) (h67 : G.Adj x6 x7) (h70 : G.Adj x7 x0) : False := by
  have hnd' : ([x0, x1, x2, x3, x4, x5, x6] ++ [x7]).Nodup := hnd
  obtain ⟨hP, -, hdis⟩ := List.nodup_append.mp hnd'
  obtain ⟨u, p, hp, hplen⟩ := KGen.CCKP43M.glue_path_cycle (G := G) [x0, x1, x2, x3, x4, x5, x6] [x7]
    (by simp) rfl rfl hP (ch7 h01 h12 h23 h34 h45 h56) (List.cons_ne_nil _ _)
    (List.nodup_singleton _) (List.isChain_singleton _)
    (fun q hq hqP => hdis q hqP q hq rfl) h67 h70
  exact hC8 ⟨u, p, hp, by simpa using hplen⟩

theorem pick4 (P1 P2 P3 : Fin 4 → Prop)
    (c1 : ∀ i j : Fin 4, i ≠ j → P1 i ∨ P1 j) (c2 : ∀ i j : Fin 4, i ≠ j → P2 i ∨ P2 j)
    (c3 : ∀ i j : Fin 4, i ≠ j → P3 i ∨ P3 j) :
    ∃ a b c d : Fin 4, [a, b, c, d].Nodup ∧ P1 a ∧ P2 c ∧ P2 d ∧ P3 d := by
