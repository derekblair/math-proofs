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
  by_cases p2_0 : P2 0
  · by_cases p2_1 : P2 1
    · by_cases p2_2 : P2 2
      · by_cases p2_3 : P2 3
        · by_cases p3_0 : P3 0
          · by_cases p3_1 : P3 1
            · by_cases p3_2 : P3 2
              · by_cases p3_3 : P3 3
                · by_cases p1_0 : P1 0
                  · exact ⟨0, 1, 2, 3, by decide, p1_0, p2_2, p2_3, p3_3⟩
                  · by_cases p1_1 : P1 1
                    · exact ⟨1, 0, 2, 3, by decide, p1_1, p2_2, p2_3, p3_3⟩
                    · exact ((c1 0 1 (by decide)).elim (fun h => absurd h p1_0) (fun h => absurd h p1_1))
                · by_cases p1_0 : P1 0
                  · exact ⟨0, 1, 3, 2, by decide, p1_0, p2_3, p2_2, p3_2⟩
                  · by_cases p1_1 : P1 1
                    · exact ⟨1, 0, 3, 2, by decide, p1_1, p2_3, p2_2, p3_2⟩
                    · exact ((c1 0 1 (by decide)).elim (fun h => absurd h p1_0) (fun h => absurd h p1_1))
              · by_cases p3_3 : P3 3
                · by_cases p1_0 : P1 0
                  · exact ⟨0, 1, 2, 3, by decide, p1_0, p2_2, p2_3, p3_3⟩
                  · by_cases p1_1 : P1 1
                    · exact ⟨1, 0, 2, 3, by decide, p1_1, p2_2, p2_3, p3_3⟩
                    · exact ((c1 0 1 (by decide)).elim (fun h => absurd h p1_0) (fun h => absurd h p1_1))
                · exact ((c3 2 3 (by decide)).elim (fun h => absurd h p3_2) (fun h => absurd h p3_3))
            · by_cases p3_2 : P3 2
              · by_cases p3_3 : P3 3
                · by_cases p1_0 : P1 0
                  · exact ⟨0, 1, 2, 3, by decide, p1_0, p2_2, p2_3, p3_3⟩
                  · by_cases p1_1 : P1 1
                    · exact ⟨1, 0, 2, 3, by decide, p1_1, p2_2, p2_3, p3_3⟩
                    · exact ((c1 0 1 (by decide)).elim (fun h => absurd h p1_0) (fun h => absurd h p1_1))
                · exact ((c3 1 3 (by decide)).elim (fun h => absurd h p3_1) (fun h => absurd h p3_3))
              · exact ((c3 1 2 (by decide)).elim (fun h => absurd h p3_1) (fun h => absurd h p3_2))
          · by_cases p3_1 : P3 1
            · by_cases p3_2 : P3 2
              · by_cases p3_3 : P3 3
                · by_cases p1_0 : P1 0
                  · exact ⟨0, 1, 2, 3, by decide, p1_0, p2_2, p2_3, p3_3⟩
                  · by_cases p1_1 : P1 1
                    · exact ⟨1, 0, 2, 3, by decide, p1_1, p2_2, p2_3, p3_3⟩
                    · exact ((c1 0 1 (by decide)).elim (fun h => absurd h p1_0) (fun h => absurd h p1_1))
                · exact ((c3 0 3 (by decide)).elim (fun h => absurd h p3_0) (fun h => absurd h p3_3))
              · exact ((c3 0 2 (by decide)).elim (fun h => absurd h p3_0) (fun h => absurd h p3_2))
            · exact ((c3 0 1 (by decide)).elim (fun h => absurd h p3_0) (fun h => absurd h p3_1))
        · by_cases p3_0 : P3 0
          · by_cases p3_1 : P3 1
            · by_cases p3_2 : P3 2
              · by_cases p3_3 : P3 3
                · by_cases p1_0 : P1 0
                  · exact ⟨0, 3, 1, 2, by decide, p1_0, p2_1, p2_2, p3_2⟩
                  · by_cases p1_1 : P1 1
                    · exact ⟨1, 3, 0, 2, by decide, p1_1, p2_0, p2_2, p3_2⟩
                    · exact ((c1 0 1 (by decide)).elim (fun h => absurd h p1_0) (fun h => absurd h p1_1))
                · by_cases p1_0 : P1 0
                  · exact ⟨0, 3, 1, 2, by decide, p1_0, p2_1, p2_2, p3_2⟩
                  · by_cases p1_1 : P1 1
                    · exact ⟨1, 3, 0, 2, by decide, p1_1, p2_0, p2_2, p3_2⟩
                    · exact ((c1 0 1 (by decide)).elim (fun h => absurd h p1_0) (fun h => absurd h p1_1))
              · by_cases p3_3 : P3 3
                · by_cases p1_0 : P1 0
                  · exact ⟨0, 3, 2, 1, by decide, p1_0, p2_2, p2_1, p3_1⟩
                  · by_cases p1_1 : P1 1
                    · exact ⟨1, 3, 2, 0, by decide, p1_1, p2_2, p2_0, p3_0⟩
                    · exact ((c1 0 1 (by decide)).elim (fun h => absurd h p1_0) (fun h => absurd h p1_1))
                · exact ((c3 2 3 (by decide)).elim (fun h => absurd h p3_2) (fun h => absurd h p3_3))
            · by_cases p3_2 : P3 2
              · by_cases p3_3 : P3 3
                · by_cases p1_0 : P1 0
                  · exact ⟨0, 3, 1, 2, by decide, p1_0, p2_1, p2_2, p3_2⟩
                  · by_cases p1_1 : P1 1
                    · exact ⟨1, 3, 0, 2, by decide, p1_1, p2_0, p2_2, p3_2⟩
                    · exact ((c1 0 1 (by decide)).elim (fun h => absurd h p1_0) (fun h => absurd h p1_1))
                · exact ((c3 1 3 (by decide)).elim (fun h => absurd h p3_1) (fun h => absurd h p3_3))
              · exact ((c3 1 2 (by decide)).elim (fun h => absurd h p3_1) (fun h => absurd h p3_2))
          · by_cases p3_1 : P3 1
            · by_cases p3_2 : P3 2
              · by_cases p3_3 : P3 3
                · by_cases p1_0 : P1 0
                  · exact ⟨0, 3, 1, 2, by decide, p1_0, p2_1, p2_2, p3_2⟩
                  · by_cases p1_1 : P1 1
                    · exact ⟨1, 3, 0, 2, by decide, p1_1, p2_0, p2_2, p3_2⟩
                    · exact ((c1 0 1 (by decide)).elim (fun h => absurd h p1_0) (fun h => absurd h p1_1))
                · exact ((c3 0 3 (by decide)).elim (fun h => absurd h p3_0) (fun h => absurd h p3_3))
              · exact ((c3 0 2 (by decide)).elim (fun h => absurd h p3_0) (fun h => absurd h p3_2))
            · exact ((c3 0 1 (by decide)).elim (fun h => absurd h p3_0) (fun h => absurd h p3_1))
      · by_cases p2_3 : P2 3
        · by_cases p3_0 : P3 0
          · by_cases p3_1 : P3 1
            · by_cases p3_2 : P3 2
              · by_cases p3_3 : P3 3
                · by_cases p1_0 : P1 0
                  · exact ⟨0, 2, 1, 3, by decide, p1_0, p2_1, p2_3, p3_3⟩
                  · by_cases p1_1 : P1 1
                    · exact ⟨1, 2, 0, 3, by decide, p1_1, p2_0, p2_3, p3_3⟩
                    · exact ((c1 0 1 (by decide)).elim (fun h => absurd h p1_0) (fun h => absurd h p1_1))
                · by_cases p1_0 : P1 0
                  · exact ⟨0, 2, 3, 1, by decide, p1_0, p2_3, p2_1, p3_1⟩
                  · by_cases p1_1 : P1 1
                    · exact ⟨1, 2, 3, 0, by decide, p1_1, p2_3, p2_0, p3_0⟩
                    · exact ((c1 0 1 (by decide)).elim (fun h => absurd h p1_0) (fun h => absurd h p1_1))
              · by_cases p3_3 : P3 3
                · by_cases p1_0 : P1 0
                  · exact ⟨0, 2, 1, 3, by decide, p1_0, p2_1, p2_3, p3_3⟩
                  · by_cases p1_1 : P1 1
                    · exact ⟨1, 2, 0, 3, by decide, p1_1, p2_0, p2_3, p3_3⟩
                    · exact ((c1 0 1 (by decide)).elim (fun h => absurd h p1_0) (fun h => absurd h p1_1))
                · exact ((c3 2 3 (by decide)).elim (fun h => absurd h p3_2) (fun h => absurd h p3_3))
            · by_cases p3_2 : P3 2
              · by_cases p3_3 : P3 3
                · by_cases p1_0 : P1 0
                  · exact ⟨0, 2, 1, 3, by decide, p1_0, p2_1, p2_3, p3_3⟩
                  · by_cases p1_1 : P1 1
                    · exact ⟨1, 2, 0, 3, by decide, p1_1, p2_0, p2_3, p3_3⟩
                    · exact ((c1 0 1 (by decide)).elim (fun h => absurd h p1_0) (fun h => absurd h p1_1))
                · exact ((c3 1 3 (by decide)).elim (fun h => absurd h p3_1) (fun h => absurd h p3_3))
              · exact ((c3 1 2 (by decide)).elim (fun h => absurd h p3_1) (fun h => absurd h p3_2))
          · by_cases p3_1 : P3 1
            · by_cases p3_2 : P3 2
              · by_cases p3_3 : P3 3
                · by_cases p1_0 : P1 0
                  · exact ⟨0, 2, 1, 3, by decide, p1_0, p2_1, p2_3, p3_3⟩
                  · by_cases p1_1 : P1 1
                    · exact ⟨1, 2, 0, 3, by decide, p1_1, p2_0, p2_3, p3_3⟩
                    · exact ((c1 0 1 (by decide)).elim (fun h => absurd h p1_0) (fun h => absurd h p1_1))
                · exact ((c3 0 3 (by decide)).elim (fun h => absurd h p3_0) (fun h => absurd h p3_3))
              · exact ((c3 0 2 (by decide)).elim (fun h => absurd h p3_0) (fun h => absurd h p3_2))
            · exact ((c3 0 1 (by decide)).elim (fun h => absurd h p3_0) (fun h => absurd h p3_1))
        · exact ((c2 2 3 (by decide)).elim (fun h => absurd h p2_2) (fun h => absurd h p2_3))
    · by_cases p2_2 : P2 2
      · by_cases p2_3 : P2 3
        · by_cases p3_0 : P3 0
          · by_cases p3_1 : P3 1
            · by_cases p3_2 : P3 2
              · by_cases p3_3 : P3 3
                · by_cases p1_0 : P1 0
                  · exact ⟨0, 1, 2, 3, by decide, p1_0, p2_2, p2_3, p3_3⟩
                  · by_cases p1_1 : P1 1
                    · exact ⟨1, 0, 2, 3, by decide, p1_1, p2_2, p2_3, p3_3⟩
                    · exact ((c1 0 1 (by decide)).elim (fun h => absurd h p1_0) (fun h => absurd h p1_1))
                · by_cases p1_0 : P1 0
                  · exact ⟨0, 1, 3, 2, by decide, p1_0, p2_3, p2_2, p3_2⟩
                  · by_cases p1_1 : P1 1
                    · exact ⟨1, 0, 3, 2, by decide, p1_1, p2_3, p2_2, p3_2⟩
                    · exact ((c1 0 1 (by decide)).elim (fun h => absurd h p1_0) (fun h => absurd h p1_1))
              · by_cases p3_3 : P3 3
                · by_cases p1_0 : P1 0
                  · exact ⟨0, 1, 2, 3, by decide, p1_0, p2_2, p2_3, p3_3⟩
                  · by_cases p1_1 : P1 1
                    · exact ⟨1, 0, 2, 3, by decide, p1_1, p2_2, p2_3, p3_3⟩
                    · exact ((c1 0 1 (by decide)).elim (fun h => absurd h p1_0) (fun h => absurd h p1_1))
                · exact ((c3 2 3 (by decide)).elim (fun h => absurd h p3_2) (fun h => absurd h p3_3))
            · by_cases p3_2 : P3 2
              · by_cases p3_3 : P3 3
                · by_cases p1_0 : P1 0
                  · exact ⟨0, 1, 2, 3, by decide, p1_0, p2_2, p2_3, p3_3⟩
                  · by_cases p1_1 : P1 1
                    · exact ⟨1, 0, 2, 3, by decide, p1_1, p2_2, p2_3, p3_3⟩
                    · exact ((c1 0 1 (by decide)).elim (fun h => absurd h p1_0) (fun h => absurd h p1_1))
                · exact ((c3 1 3 (by decide)).elim (fun h => absurd h p3_1) (fun h => absurd h p3_3))
              · exact ((c3 1 2 (by decide)).elim (fun h => absurd h p3_1) (fun h => absurd h p3_2))
          · by_cases p3_1 : P3 1
            · by_cases p3_2 : P3 2
              · by_cases p3_3 : P3 3
                · by_cases p1_0 : P1 0
                  · exact ⟨0, 1, 2, 3, by decide, p1_0, p2_2, p2_3, p3_3⟩
                  · by_cases p1_1 : P1 1
                    · exact ⟨1, 0, 2, 3, by decide, p1_1, p2_2, p2_3, p3_3⟩
                    · exact ((c1 0 1 (by decide)).elim (fun h => absurd h p1_0) (fun h => absurd h p1_1))
                · exact ((c3 0 3 (by decide)).elim (fun h => absurd h p3_0) (fun h => absurd h p3_3))
              · exact ((c3 0 2 (by decide)).elim (fun h => absurd h p3_0) (fun h => absurd h p3_2))
            · exact ((c3 0 1 (by decide)).elim (fun h => absurd h p3_0) (fun h => absurd h p3_1))
        · exact ((c2 1 3 (by decide)).elim (fun h => absurd h p2_1) (fun h => absurd h p2_3))
      · exact ((c2 1 2 (by decide)).elim (fun h => absurd h p2_1) (fun h => absurd h p2_2))
  · by_cases p2_1 : P2 1
    · by_cases p2_2 : P2 2
      · by_cases p2_3 : P2 3
        · by_cases p3_0 : P3 0
          · by_cases p3_1 : P3 1
            · by_cases p3_2 : P3 2
              · by_cases p3_3 : P3 3
                · by_cases p1_0 : P1 0
                  · exact ⟨0, 1, 2, 3, by decide, p1_0, p2_2, p2_3, p3_3⟩
                  · by_cases p1_1 : P1 1
                    · exact ⟨1, 0, 2, 3, by decide, p1_1, p2_2, p2_3, p3_3⟩
                    · exact ((c1 0 1 (by decide)).elim (fun h => absurd h p1_0) (fun h => absurd h p1_1))
                · by_cases p1_0 : P1 0
                  · exact ⟨0, 1, 3, 2, by decide, p1_0, p2_3, p2_2, p3_2⟩
                  · by_cases p1_1 : P1 1
                    · exact ⟨1, 0, 3, 2, by decide, p1_1, p2_3, p2_2, p3_2⟩
                    · exact ((c1 0 1 (by decide)).elim (fun h => absurd h p1_0) (fun h => absurd h p1_1))
              · by_cases p3_3 : P3 3
                · by_cases p1_0 : P1 0
                  · exact ⟨0, 1, 2, 3, by decide, p1_0, p2_2, p2_3, p3_3⟩
                  · by_cases p1_1 : P1 1
                    · exact ⟨1, 0, 2, 3, by decide, p1_1, p2_2, p2_3, p3_3⟩
                    · exact ((c1 0 1 (by decide)).elim (fun h => absurd h p1_0) (fun h => absurd h p1_1))
                · exact ((c3 2 3 (by decide)).elim (fun h => absurd h p3_2) (fun h => absurd h p3_3))
            · by_cases p3_2 : P3 2
              · by_cases p3_3 : P3 3
                · by_cases p1_0 : P1 0
                  · exact ⟨0, 1, 2, 3, by decide, p1_0, p2_2, p2_3, p3_3⟩
                  · by_cases p1_1 : P1 1
                    · exact ⟨1, 0, 2, 3, by decide, p1_1, p2_2, p2_3, p3_3⟩
                    · exact ((c1 0 1 (by decide)).elim (fun h => absurd h p1_0) (fun h => absurd h p1_1))
                · exact ((c3 1 3 (by decide)).elim (fun h => absurd h p3_1) (fun h => absurd h p3_3))
              · exact ((c3 1 2 (by decide)).elim (fun h => absurd h p3_1) (fun h => absurd h p3_2))
          · by_cases p3_1 : P3 1
            · by_cases p3_2 : P3 2
              · by_cases p3_3 : P3 3
                · by_cases p1_0 : P1 0
                  · exact ⟨0, 1, 2, 3, by decide, p1_0, p2_2, p2_3, p3_3⟩
                  · by_cases p1_1 : P1 1
                    · exact ⟨1, 0, 2, 3, by decide, p1_1, p2_2, p2_3, p3_3⟩
                    · exact ((c1 0 1 (by decide)).elim (fun h => absurd h p1_0) (fun h => absurd h p1_1))
                · exact ((c3 0 3 (by decide)).elim (fun h => absurd h p3_0) (fun h => absurd h p3_3))
              · exact ((c3 0 2 (by decide)).elim (fun h => absurd h p3_0) (fun h => absurd h p3_2))
            · exact ((c3 0 1 (by decide)).elim (fun h => absurd h p3_0) (fun h => absurd h p3_1))
        · exact ((c2 0 3 (by decide)).elim (fun h => absurd h p2_0) (fun h => absurd h p2_3))
      · exact ((c2 0 2 (by decide)).elim (fun h => absurd h p2_0) (fun h => absurd h p2_2))
    · exact ((c2 0 1 (by decide)).elim (fun h => absurd h p2_0) (fun h => absurd h p2_1))

theorem w2a_c8 {V : Type*} {G : SimpleGraph V} (hC8 : IsC2kFree G 4)
    {z w1 w2 w3 : V} {q : Fin 4 → V} (hq : Function.Injective q)
    (hzq : ∀ i, z ≠ q i) (hw1q : ∀ i, w1 ≠ q i) (hw2q : ∀ i, w2 ≠ q i) (hw3q : ∀ i, w3 ≠ q i)
    (hz1 : z ≠ w1) (hz2 : z ≠ w2) (hz3 : z ≠ w3) (h12 : w1 ≠ w2) (h13 : w1 ≠ w3) (h23 : w2 ≠ w3)
    (hQ : ∀ i j, i ≠ j → G.Adj (q i) (q j))
    (a1 : G.Adj z w1) (_a2 : G.Adj z w2) (a3 : G.Adj z w3)
    (c1 : ∀ i j : Fin 4, i ≠ j → G.Adj w1 (q i) ∨ G.Adj w1 (q j))
    (c2 : ∀ i j : Fin 4, i ≠ j → G.Adj w2 (q i) ∨ G.Adj w2 (q j))
    (c3 : ∀ i j : Fin 4, i ≠ j → G.Adj w3 (q i) ∨ G.Adj w3 (q j)) : False := by
  obtain ⟨a, b, c, d, hd, h1a, h2c, h2d, h3d⟩ :=
    pick4 (fun i => G.Adj w1 (q i)) (fun i => G.Adj w2 (q i)) (fun i => G.Adj w3 (q i)) c1 c2 c3
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd, -⟩ := hd
  refine c8_of_vertices hC8 (x0 := z) (x1 := w1) (x2 := q a) (x3 := q b) (x4 := q c) (x5 := w2)
    (x6 := q d) (x7 := w3) ?_ a1 h1a (hQ a b hab) (hQ b c hbc) h2c.symm h2d h3d.symm a3.symm
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, hq.eq_iff]
  refine ⟨⟨hz1, hzq a, hzq b, hzq c, hz2, hzq d, hz3⟩, ⟨hw1q a, hw1q b, hw1q c, h12, hw1q d, h13⟩,
    ⟨hab, hac, fun h => hw2q a h.symm, had, fun h => hw3q a h.symm⟩,
    ⟨hbc, fun h => hw2q b h.symm, hbd, fun h => hw3q b h.symm⟩,
    ⟨fun h => hw2q c h.symm, hcd, fun h => hw3q c h.symm⟩, ⟨hw2q d, h23⟩,
    ⟨fun h => hw3q d h.symm, not_false, List.nodup_nil⟩⟩

end
end K4D12
