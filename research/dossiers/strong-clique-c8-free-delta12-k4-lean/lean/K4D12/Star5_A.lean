module

public import K4D12.Star5Base

/-! `K4D12.Star5_A`: half of the generated Lemma 4.1 case tree (`tools/gen_star5.py`, branch
`h01 = True`). Native, Neon review pending. -/

namespace K4D12

open SimpleGraph KGen KGLow

@[expose] public section

theorem star5_a {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (u : Fin 5 → V)
    (h01 : G.Adj (u 0) (u 1))
    (hE : 4 ≤ (FG G u).edgeFinset.card) :
    (∃ (L : ℕ) (c : SimpleCycle 5 L), cycWt (edgeWeight G u) c = 8) ∨
      ∃ z : Fin 5, ∀ i j : Fin 5, i ≠ j → (¬ G.Adj (u i) (u j) ↔ (i = z ∨ j = z)) := by
  by_cases h23 : G.Adj (u 2) (u 3)
  · by_cases h04 : G.Adj (u 0) (u 4)
    · by_cases h14 : G.Adj (u 1) (u 4)
      · by_cases h02 : G.Adj (u 0) (u 2)
        · by_cases h13 : G.Adj (u 1) (u 3)
          · by_cases h03 : G.Adj (u 0) (u 3)
            · exact absurd hE (few5 G u 0 1 0 2 0 3 0 4 1 3 1 4 2 3 (by decide) h01 h02 h03 h04 h13 h14 h23)
            · by_cases h12 : G.Adj (u 1) (u 2)
              · exact absurd hE (few5 G u 0 1 0 2 0 4 1 2 1 3 1 4 2 3 (by decide) h01 h02 h04 h12 h13 h14 h23)
              · by_cases h24 : G.Adj (u 2) (u 4)
                · exact absurd hE (few5 G u 0 1 0 2 0 4 1 3 1 4 2 3 2 4 (by decide) h01 h02 h04 h13 h14 h23 h24)
                · exact Or.inl ⟨5, ⟨by decide, ![0, 3, 1, 2, 4], by decide⟩, by
                    rw [cyc5, ew2 G u h03, ew1 G u h13.symm, ew2 G u h12, ew2 G u h24, ew1 G u h04.symm]⟩
          · by_cases h24 : G.Adj (u 2) (u 4)
            · by_cases h12 : G.Adj (u 1) (u 2)
              · exact absurd hE (few5 G u 0 1 0 2 0 4 1 2 1 4 2 3 2 4 (by decide) h01 h02 h04 h12 h14 h23 h24)
              · by_cases h03 : G.Adj (u 0) (u 3)
                · exact absurd hE (few5 G u 0 1 0 2 0 3 0 4 1 4 2 3 2 4 (by decide) h01 h02 h03 h04 h14 h23 h24)
                · exact Or.inl ⟨5, ⟨by decide, ![0, 3, 1, 2, 4], by decide⟩, by
                    rw [cyc5, ew2 G u h03, ew2 G u (fun h => h13 h.symm), ew2 G u h12, ew1 G u h24, ew1 G u h04.symm]⟩
            · by_cases h03 : G.Adj (u 0) (u 3)
              · by_cases h12 : G.Adj (u 1) (u 2)
                · exact absurd hE (few5 G u 0 1 0 2 0 3 0 4 1 2 1 4 2 3 (by decide) h01 h02 h03 h04 h12 h14 h23)
                · exact Or.inl ⟨5, ⟨by decide, ![0, 3, 1, 2, 4], by decide⟩, by
                    rw [cyc5, ew1 G u h03, ew2 G u (fun h => h13 h.symm), ew2 G u h12, ew2 G u h24, ew1 G u h04.symm]⟩
              · exact Or.inl ⟨5, ⟨by decide, ![0, 2, 4, 1, 3], by decide⟩, by
                  rw [cyc5, ew1 G u h02, ew2 G u h24, ew1 G u h14.symm, ew2 G u h13, ew2 G u (fun h => h03 h.symm)]⟩
        · by_cases h13 : G.Adj (u 1) (u 3)
          · by_cases h34 : G.Adj (u 3) (u 4)
            · by_cases h03 : G.Adj (u 0) (u 3)
              · exact absurd hE (few5 G u 0 1 0 3 0 4 1 3 1 4 2 3 3 4 (by decide) h01 h03 h04 h13 h14 h23 h34)
              · by_cases h12 : G.Adj (u 1) (u 2)
                · exact absurd hE (few5 G u 0 1 0 4 1 2 1 3 1 4 2 3 3 4 (by decide) h01 h04 h12 h13 h14 h23 h34)
                · exact Or.inl ⟨5, ⟨by decide, ![0, 2, 1, 4, 3], by decide⟩, by
                    rw [cyc5, ew2 G u h02, ew2 G u (fun h => h12 h.symm), ew1 G u h14, ew1 G u h34.symm, ew2 G u (fun h => h03 h.symm)]⟩
            · by_cases h12 : G.Adj (u 1) (u 2)
              · by_cases h03 : G.Adj (u 0) (u 3)
                · exact absurd hE (few5 G u 0 1 0 3 0 4 1 2 1 3 1 4 2 3 (by decide) h01 h03 h04 h12 h13 h14 h23)
                · exact Or.inl ⟨5, ⟨by decide, ![0, 2, 1, 4, 3], by decide⟩, by
                    rw [cyc5, ew2 G u h02, ew1 G u h12.symm, ew1 G u h14, ew2 G u (fun h => h34 h.symm), ew2 G u (fun h => h03 h.symm)]⟩
              · exact Or.inl ⟨5, ⟨by decide, ![0, 2, 1, 3, 4], by decide⟩, by
                  rw [cyc5, ew2 G u h02, ew2 G u (fun h => h12 h.symm), ew1 G u h13, ew2 G u h34, ew1 G u h04.symm]⟩
          · by_cases h24 : G.Adj (u 2) (u 4)
            · by_cases h03 : G.Adj (u 0) (u 3)
              · by_cases h34 : G.Adj (u 3) (u 4)
                · exact absurd hE (few5 G u 0 1 0 3 0 4 1 4 2 3 2 4 3 4 (by decide) h01 h03 h04 h14 h23 h24 h34)
                · exact Or.inl ⟨5, ⟨by decide, ![0, 1, 3, 4, 2], by decide⟩, by
                    rw [cyc5, ew1 G u h01, ew2 G u h13, ew2 G u h34, ew1 G u h24.symm, ew2 G u (fun h => h02 h.symm)]⟩
              · exact Or.inl ⟨5, ⟨by decide, ![0, 2, 4, 1, 3], by decide⟩, by
                  rw [cyc5, ew2 G u h02, ew1 G u h24, ew1 G u h14.symm, ew2 G u h13, ew2 G u (fun h => h03 h.symm)]⟩
            · by_cases h03 : G.Adj (u 0) (u 3)
              · exact Or.inl ⟨5, ⟨by decide, ![0, 2, 4, 1, 3], by decide⟩, by
                  rw [cyc5, ew2 G u h02, ew2 G u h24, ew1 G u h14.symm, ew2 G u h13, ew1 G u h03.symm]⟩
              · by_cases h12 : G.Adj (u 1) (u 2)
                · exact Or.inl ⟨5, ⟨by decide, ![0, 3, 1, 2, 4], by decide⟩, by
                    rw [cyc5, ew2 G u h03, ew2 G u (fun h => h13 h.symm), ew1 G u h12, ew2 G u h24, ew1 G u h04.symm]⟩
                · exact Or.inl ⟨4, ⟨by decide, ![0, 2, 1, 3], by decide⟩, by
                    rw [cyc4, ew2 G u h02, ew2 G u (fun h => h12 h.symm), ew2 G u h13, ew2 G u (fun h => h03 h.symm)]⟩
      · by_cases h02 : G.Adj (u 0) (u 2)
        · by_cases h03 : G.Adj (u 0) (u 3)
          · by_cases h12 : G.Adj (u 1) (u 2)
            · by_cases h13 : G.Adj (u 1) (u 3)
              · exact absurd hE (few5 G u 0 1 0 2 0 3 0 4 1 2 1 3 2 3 (by decide) h01 h02 h03 h04 h12 h13 h23)
              · by_cases h24 : G.Adj (u 2) (u 4)
                · exact absurd hE (few5 G u 0 1 0 2 0 3 0 4 1 2 2 3 2 4 (by decide) h01 h02 h03 h04 h12 h23 h24)
                · exact Or.inl ⟨5, ⟨by decide, ![0, 2, 4, 1, 3], by decide⟩, by
                    rw [cyc5, ew1 G u h02, ew2 G u h24, ew2 G u (fun h => h14 h.symm), ew2 G u h13, ew1 G u h03.symm]⟩
            · by_cases h34 : G.Adj (u 3) (u 4)
              · by_cases h13 : G.Adj (u 1) (u 3)
                · exact absurd hE (few5 G u 0 1 0 2 0 3 0 4 1 3 2 3 3 4 (by decide) h01 h02 h03 h04 h13 h23 h34)
                · by_cases h24 : G.Adj (u 2) (u 4)
                  · exact absurd hE (few5 G u 0 1 0 2 0 3 0 4 2 3 2 4 3 4 (by decide) h01 h02 h03 h04 h23 h24 h34)
                  · exact Or.inl ⟨5, ⟨by decide, ![0, 2, 4, 1, 3], by decide⟩, by
                      rw [cyc5, ew1 G u h02, ew2 G u h24, ew2 G u (fun h => h14 h.symm), ew2 G u h13, ew1 G u h03.symm]⟩
              · exact Or.inl ⟨5, ⟨by decide, ![0, 2, 1, 4, 3], by decide⟩, by
                  rw [cyc5, ew1 G u h02, ew2 G u (fun h => h12 h.symm), ew2 G u h14, ew2 G u (fun h => h34 h.symm), ew1 G u h03.symm]⟩
          · by_cases h12 : G.Adj (u 1) (u 2)
            · by_cases h24 : G.Adj (u 2) (u 4)
              · by_cases h13 : G.Adj (u 1) (u 3)
                · exact absurd hE (few5 G u 0 1 0 2 0 4 1 2 1 3 2 3 2 4 (by decide) h01 h02 h04 h12 h13 h23 h24)
                · exact Or.inl ⟨5, ⟨by decide, ![0, 2, 4, 1, 3], by decide⟩, by
                    rw [cyc5, ew1 G u h02, ew1 G u h24, ew2 G u (fun h => h14 h.symm), ew2 G u h13, ew2 G u (fun h => h03 h.symm)]⟩
              · exact Or.inl ⟨5, ⟨by decide, ![0, 1, 4, 2, 3], by decide⟩, by
                  rw [cyc5, ew1 G u h01, ew2 G u h14, ew2 G u (fun h => h24 h.symm), ew1 G u h23, ew2 G u (fun h => h03 h.symm)]⟩
            · exact Or.inl ⟨5, ⟨by decide, ![0, 3, 2, 1, 4], by decide⟩, by
                rw [cyc5, ew2 G u h03, ew1 G u h23.symm, ew2 G u (fun h => h12 h.symm), ew2 G u h14, ew1 G u h04.symm]⟩
        · by_cases h13 : G.Adj (u 1) (u 3)
          · by_cases h34 : G.Adj (u 3) (u 4)
            · by_cases h03 : G.Adj (u 0) (u 3)
              · by_cases h12 : G.Adj (u 1) (u 2)
                · exact absurd hE (few5 G u 0 1 0 3 0 4 1 2 1 3 2 3 3 4 (by decide) h01 h03 h04 h12 h13 h23 h34)
                · exact Or.inl ⟨5, ⟨by decide, ![0, 2, 1, 4, 3], by decide⟩, by
                    rw [cyc5, ew2 G u h02, ew2 G u (fun h => h12 h.symm), ew2 G u h14, ew1 G u h34.symm, ew1 G u h03.symm]⟩
              · by_cases h12 : G.Adj (u 1) (u 2)
                · exact Or.inl ⟨5, ⟨by decide, ![0, 2, 1, 4, 3], by decide⟩, by
                    rw [cyc5, ew2 G u h02, ew1 G u h12.symm, ew2 G u h14, ew1 G u h34.symm, ew2 G u (fun h => h03 h.symm)]⟩
                · exact Or.inl ⟨5, ⟨by decide, ![0, 3, 2, 1, 4], by decide⟩, by
                    rw [cyc5, ew2 G u h03, ew1 G u h23.symm, ew2 G u (fun h => h12 h.symm), ew2 G u h14, ew1 G u h04.symm]⟩
            · exact Or.inl ⟨5, ⟨by decide, ![0, 1, 4, 3, 2], by decide⟩, by
                rw [cyc5, ew1 G u h01, ew2 G u h14, ew2 G u (fun h => h34 h.symm), ew1 G u h23.symm, ew2 G u (fun h => h02 h.symm)]⟩
          · exact Or.inl ⟨5, ⟨by decide, ![0, 2, 3, 1, 4], by decide⟩, by
              rw [cyc5, ew2 G u h02, ew1 G u h23, ew2 G u (fun h => h13 h.symm), ew2 G u h14, ew1 G u h04.symm]⟩
    · by_cases h12 : G.Adj (u 1) (u 2)
      · by_cases h13 : G.Adj (u 1) (u 3)
        · by_cases h02 : G.Adj (u 0) (u 2)
          · by_cases h03 : G.Adj (u 0) (u 3)
            · by_cases h14 : G.Adj (u 1) (u 4)
              · exact absurd hE (few5 G u 0 1 0 2 0 3 1 2 1 3 1 4 2 3 (by decide) h01 h02 h03 h12 h13 h14 h23)
              · by_cases h24 : G.Adj (u 2) (u 4)
                · exact absurd hE (few5 G u 0 1 0 2 0 3 1 2 1 3 2 3 2 4 (by decide) h01 h02 h03 h12 h13 h23 h24)
                · by_cases h34 : G.Adj (u 3) (u 4)
                  · exact absurd hE (few5 G u 0 1 0 2 0 3 1 2 1 3 2 3 3 4 (by decide) h01 h02 h03 h12 h13 h23 h34)
                  · exact Or.inr ⟨4, star_iff G u 4 (by
                      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)⟩
            · by_cases h14 : G.Adj (u 1) (u 4)
              · by_cases h24 : G.Adj (u 2) (u 4)
                · exact absurd hE (few5 G u 0 1 0 2 1 2 1 3 1 4 2 3 2 4 (by decide) h01 h02 h12 h13 h14 h23 h24)
                · exact Or.inl ⟨5, ⟨by decide, ![0, 3, 1, 2, 4], by decide⟩, by
                    rw [cyc5, ew2 G u h03, ew1 G u h13.symm, ew1 G u h12, ew2 G u h24, ew2 G u (fun h => h04 h.symm)]⟩
              · exact Or.inl ⟨5, ⟨by decide, ![0, 3, 2, 1, 4], by decide⟩, by
                  rw [cyc5, ew2 G u h03, ew1 G u h23.symm, ew1 G u h12.symm, ew2 G u h14, ew2 G u (fun h => h04 h.symm)]⟩
          · by_cases h14 : G.Adj (u 1) (u 4)
            · by_cases h34 : G.Adj (u 3) (u 4)
              · by_cases h03 : G.Adj (u 0) (u 3)
                · exact absurd hE (few5 G u 0 1 0 3 1 2 1 3 1 4 2 3 3 4 (by decide) h01 h03 h12 h13 h14 h23 h34)
                · by_cases h24 : G.Adj (u 2) (u 4)
                  · exact absurd hE (few5 G u 0 1 1 2 1 3 1 4 2 3 2 4 3 4 (by decide) h01 h12 h13 h14 h23 h24 h34)
                  · exact Or.inl ⟨5, ⟨by decide, ![0, 2, 4, 1, 3], by decide⟩, by
                      rw [cyc5, ew2 G u h02, ew2 G u h24, ew1 G u h14.symm, ew1 G u h13, ew2 G u (fun h => h03 h.symm)]⟩
              · exact Or.inl ⟨5, ⟨by decide, ![0, 2, 1, 3, 4], by decide⟩, by
                  rw [cyc5, ew2 G u h02, ew1 G u h12.symm, ew1 G u h13, ew2 G u h34, ew2 G u (fun h => h04 h.symm)]⟩
            · exact Or.inl ⟨5, ⟨by decide, ![0, 2, 3, 1, 4], by decide⟩, by
                rw [cyc5, ew2 G u h02, ew1 G u h23, ew1 G u h13.symm, ew2 G u h14, ew2 G u (fun h => h04 h.symm)]⟩
        · by_cases h24 : G.Adj (u 2) (u 4)
          · by_cases h03 : G.Adj (u 0) (u 3)
            · by_cases h02 : G.Adj (u 0) (u 2)
              · by_cases h14 : G.Adj (u 1) (u 4)
                · exact absurd hE (few5 G u 0 1 0 2 0 3 1 2 1 4 2 3 2 4 (by decide) h01 h02 h03 h12 h14 h23 h24)
                · exact Or.inl ⟨5, ⟨by decide, ![0, 2, 3, 1, 4], by decide⟩, by
                    rw [cyc5, ew1 G u h02, ew1 G u h23, ew2 G u (fun h => h13 h.symm), ew2 G u h14, ew2 G u (fun h => h04 h.symm)]⟩
              · by_cases h14 : G.Adj (u 1) (u 4)
                · exact Or.inl ⟨5, ⟨by decide, ![0, 2, 3, 1, 4], by decide⟩, by
                    rw [cyc5, ew2 G u h02, ew1 G u h23, ew2 G u (fun h => h13 h.symm), ew1 G u h14, ew2 G u (fun h => h04 h.symm)]⟩
                · exact Or.inl ⟨5, ⟨by decide, ![0, 2, 4, 1, 3], by decide⟩, by
                    rw [cyc5, ew2 G u h02, ew1 G u h24, ew2 G u (fun h => h14 h.symm), ew2 G u h13, ew1 G u h03.symm]⟩
            · exact Or.inl ⟨5, ⟨by decide, ![0, 3, 1, 2, 4], by decide⟩, by
                rw [cyc5, ew2 G u h03, ew2 G u (fun h => h13 h.symm), ew1 G u h12, ew1 G u h24, ew2 G u (fun h => h04 h.symm)]⟩
          · exact Or.inl ⟨5, ⟨by decide, ![0, 1, 3, 2, 4], by decide⟩, by
              rw [cyc5, ew1 G u h01, ew2 G u h13, ew1 G u h23.symm, ew2 G u h24, ew2 G u (fun h => h04 h.symm)]⟩
      · by_cases h34 : G.Adj (u 3) (u 4)
        · by_cases h03 : G.Adj (u 0) (u 3)
          · by_cases h14 : G.Adj (u 1) (u 4)
            · by_cases h13 : G.Adj (u 1) (u 3)
              · by_cases h02 : G.Adj (u 0) (u 2)
                · exact absurd hE (few5 G u 0 1 0 2 0 3 1 3 1 4 2 3 3 4 (by decide) h01 h02 h03 h13 h14 h23 h34)
                · exact Or.inl ⟨5, ⟨by decide, ![0, 2, 1, 3, 4], by decide⟩, by
                    rw [cyc5, ew2 G u h02, ew2 G u (fun h => h12 h.symm), ew1 G u h13, ew1 G u h34, ew2 G u (fun h => h04 h.symm)]⟩
              · by_cases h02 : G.Adj (u 0) (u 2)
                · exact Or.inl ⟨5, ⟨by decide, ![0, 2, 1, 3, 4], by decide⟩, by
                    rw [cyc5, ew1 G u h02, ew2 G u (fun h => h12 h.symm), ew2 G u h13, ew1 G u h34, ew2 G u (fun h => h04 h.symm)]⟩
                · exact Or.inl ⟨5, ⟨by decide, ![0, 2, 3, 1, 4], by decide⟩, by
                    rw [cyc5, ew2 G u h02, ew1 G u h23, ew2 G u (fun h => h13 h.symm), ew1 G u h14, ew2 G u (fun h => h04 h.symm)]⟩
            · exact Or.inl ⟨5, ⟨by decide, ![0, 3, 2, 1, 4], by decide⟩, by
                rw [cyc5, ew1 G u h03, ew1 G u h23.symm, ew2 G u (fun h => h12 h.symm), ew2 G u h14, ew2 G u (fun h => h04 h.symm)]⟩
          · by_cases h14 : G.Adj (u 1) (u 4)
            · exact Or.inl ⟨5, ⟨by decide, ![0, 3, 2, 1, 4], by decide⟩, by
                rw [cyc5, ew2 G u h03, ew1 G u h23.symm, ew2 G u (fun h => h12 h.symm), ew1 G u h14, ew2 G u (fun h => h04 h.symm)]⟩
            · by_cases h02 : G.Adj (u 0) (u 2)
              · exact Or.inl ⟨5, ⟨by decide, ![0, 2, 1, 4, 3], by decide⟩, by
                  rw [cyc5, ew1 G u h02, ew2 G u (fun h => h12 h.symm), ew2 G u h14, ew1 G u h34.symm, ew2 G u (fun h => h03 h.symm)]⟩
              · exact Or.inl ⟨4, ⟨by decide, ![0, 2, 1, 4], by decide⟩, by
                  rw [cyc4, ew2 G u h02, ew2 G u (fun h => h12 h.symm), ew2 G u h14, ew2 G u (fun h => h04 h.symm)]⟩
        · exact Or.inl ⟨5, ⟨by decide, ![0, 1, 2, 3, 4], by decide⟩, by
            rw [cyc5, ew1 G u h01, ew2 G u h12, ew1 G u h23, ew2 G u h34, ew2 G u (fun h => h04 h.symm)]⟩
  · by_cases h04 : G.Adj (u 0) (u 4)
    · by_cases h12 : G.Adj (u 1) (u 2)
      · by_cases h14 : G.Adj (u 1) (u 4)
        · by_cases h02 : G.Adj (u 0) (u 2)
          · by_cases h24 : G.Adj (u 2) (u 4)
            · by_cases h03 : G.Adj (u 0) (u 3)
              · exact absurd hE (few5 G u 0 1 0 2 0 3 0 4 1 2 1 4 2 4 (by decide) h01 h02 h03 h04 h12 h14 h24)
              · by_cases h13 : G.Adj (u 1) (u 3)
                · exact absurd hE (few5 G u 0 1 0 2 0 4 1 2 1 3 1 4 2 4 (by decide) h01 h02 h04 h12 h13 h14 h24)
                · by_cases h34 : G.Adj (u 3) (u 4)
                  · exact absurd hE (few5 G u 0 1 0 2 0 4 1 2 1 4 2 4 3 4 (by decide) h01 h02 h04 h12 h14 h24 h34)
                  · exact Or.inr ⟨3, star_iff G u 3 (by
                      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)⟩
            · by_cases h03 : G.Adj (u 0) (u 3)
              · by_cases h13 : G.Adj (u 1) (u 3)
                · exact absurd hE (few5 G u 0 1 0 2 0 3 0 4 1 2 1 3 1 4 (by decide) h01 h02 h03 h04 h12 h13 h14)
                · exact Or.inl ⟨5, ⟨by decide, ![0, 1, 3, 2, 4], by decide⟩, by
                    rw [cyc5, ew1 G u h01, ew2 G u h13, ew2 G u (fun h => h23 h.symm), ew2 G u h24, ew1 G u h04.symm]⟩
              · exact Or.inl ⟨5, ⟨by decide, ![0, 1, 4, 2, 3], by decide⟩, by
                  rw [cyc5, ew1 G u h01, ew1 G u h14, ew2 G u (fun h => h24 h.symm), ew2 G u h23, ew2 G u (fun h => h03 h.symm)]⟩
          · by_cases h13 : G.Adj (u 1) (u 3)
            · by_cases h34 : G.Adj (u 3) (u 4)
              · by_cases h03 : G.Adj (u 0) (u 3)
                · exact absurd hE (few5 G u 0 1 0 3 0 4 1 2 1 3 1 4 3 4 (by decide) h01 h03 h04 h12 h13 h14 h34)
                · by_cases h24 : G.Adj (u 2) (u 4)
                  · exact absurd hE (few5 G u 0 1 0 4 1 2 1 3 1 4 2 4 3 4 (by decide) h01 h04 h12 h13 h14 h24 h34)
                  · exact Or.inl ⟨5, ⟨by decide, ![0, 1, 4, 2, 3], by decide⟩, by
                      rw [cyc5, ew1 G u h01, ew1 G u h14, ew2 G u (fun h => h24 h.symm), ew2 G u h23, ew2 G u (fun h => h03 h.symm)]⟩
              · exact Or.inl ⟨5, ⟨by decide, ![0, 1, 4, 3, 2], by decide⟩, by
                  rw [cyc5, ew1 G u h01, ew1 G u h14, ew2 G u (fun h => h34 h.symm), ew2 G u (fun h => h23 h.symm), ew2 G u (fun h => h02 h.symm)]⟩
            · exact Or.inl ⟨5, ⟨by decide, ![0, 2, 3, 1, 4], by decide⟩, by
                rw [cyc5, ew2 G u h02, ew2 G u h23, ew2 G u (fun h => h13 h.symm), ew1 G u h14, ew1 G u h04.symm]⟩
        · by_cases h03 : G.Adj (u 0) (u 3)
          · by_cases h24 : G.Adj (u 2) (u 4)
            · by_cases h02 : G.Adj (u 0) (u 2)
              · by_cases h13 : G.Adj (u 1) (u 3)
                · exact absurd hE (few5 G u 0 1 0 2 0 3 0 4 1 2 1 3 2 4 (by decide) h01 h02 h03 h04 h12 h13 h24)
                · exact Or.inl ⟨5, ⟨by decide, ![0, 2, 3, 1, 4], by decide⟩, by
                    rw [cyc5, ew1 G u h02, ew2 G u h23, ew2 G u (fun h => h13 h.symm), ew2 G u h14, ew1 G u h04.symm]⟩
              · by_cases h13 : G.Adj (u 1) (u 3)
                · exact Or.inl ⟨5, ⟨by decide, ![0, 2, 3, 1, 4], by decide⟩, by
                    rw [cyc5, ew2 G u h02, ew2 G u h23, ew1 G u h13.symm, ew2 G u h14, ew1 G u h04.symm]⟩
                · exact Or.inl ⟨5, ⟨by decide, ![0, 2, 4, 1, 3], by decide⟩, by
                    rw [cyc5, ew2 G u h02, ew1 G u h24, ew2 G u (fun h => h14 h.symm), ew2 G u h13, ew1 G u h03.symm]⟩
            · exact Or.inl ⟨5, ⟨by decide, ![0, 1, 4, 2, 3], by decide⟩, by
                rw [cyc5, ew1 G u h01, ew2 G u h14, ew2 G u (fun h => h24 h.symm), ew2 G u h23, ew1 G u h03.symm]⟩
          · exact Or.inl ⟨5, ⟨by decide, ![0, 3, 2, 1, 4], by decide⟩, by
              rw [cyc5, ew2 G u h03, ew2 G u (fun h => h23 h.symm), ew1 G u h12.symm, ew2 G u h14, ew1 G u h04.symm]⟩
      · by_cases h34 : G.Adj (u 3) (u 4)
        · by_cases h03 : G.Adj (u 0) (u 3)
          · by_cases h14 : G.Adj (u 1) (u 4)
            · by_cases h13 : G.Adj (u 1) (u 3)
              · by_cases h02 : G.Adj (u 0) (u 2)
                · exact absurd hE (few5 G u 0 1 0 2 0 3 0 4 1 3 1 4 3 4 (by decide) h01 h02 h03 h04 h13 h14 h34)
                · by_cases h24 : G.Adj (u 2) (u 4)
                  · exact absurd hE (few5 G u 0 1 0 3 0 4 1 3 1 4 2 4 3 4 (by decide) h01 h03 h04 h13 h14 h24 h34)
                  · exact Or.inr ⟨2, star_iff G u 2 (by
                      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)⟩
              · by_cases h02 : G.Adj (u 0) (u 2)
                · by_cases h24 : G.Adj (u 2) (u 4)
                  · exact absurd hE (few5 G u 0 1 0 2 0 3 0 4 1 4 2 4 3 4 (by decide) h01 h02 h03 h04 h14 h24 h34)
                  · exact Or.inl ⟨5, ⟨by decide, ![0, 1, 3, 2, 4], by decide⟩, by
                      rw [cyc5, ew1 G u h01, ew2 G u h13, ew2 G u (fun h => h23 h.symm), ew2 G u h24, ew1 G u h04.symm]⟩
                · exact Or.inl ⟨5, ⟨by decide, ![0, 2, 1, 3, 4], by decide⟩, by
                    rw [cyc5, ew2 G u h02, ew2 G u (fun h => h12 h.symm), ew2 G u h13, ew1 G u h34, ew1 G u h04.symm]⟩
            · exact Or.inl ⟨5, ⟨by decide, ![0, 3, 2, 1, 4], by decide⟩, by
                rw [cyc5, ew1 G u h03, ew2 G u (fun h => h23 h.symm), ew2 G u (fun h => h12 h.symm), ew2 G u h14, ew1 G u h04.symm]⟩
          · by_cases h14 : G.Adj (u 1) (u 4)
            · exact Or.inl ⟨5, ⟨by decide, ![0, 3, 2, 1, 4], by decide⟩, by
                rw [cyc5, ew2 G u h03, ew2 G u (fun h => h23 h.symm), ew2 G u (fun h => h12 h.symm), ew1 G u h14, ew1 G u h04.symm]⟩
            · by_cases h02 : G.Adj (u 0) (u 2)
              · exact Or.inl ⟨5, ⟨by decide, ![0, 2, 1, 4, 3], by decide⟩, by
                  rw [cyc5, ew1 G u h02, ew2 G u (fun h => h12 h.symm), ew2 G u h14, ew1 G u h34.symm, ew2 G u (fun h => h03 h.symm)]⟩
              · exact Or.inl ⟨5, ⟨by decide, ![0, 1, 4, 3, 2], by decide⟩, by
                  rw [cyc5, ew1 G u h01, ew2 G u h14, ew1 G u h34.symm, ew2 G u (fun h => h23 h.symm), ew2 G u (fun h => h02 h.symm)]⟩
        · exact Or.inl ⟨5, ⟨by decide, ![0, 1, 2, 3, 4], by decide⟩, by
            rw [cyc5, ew1 G u h01, ew2 G u h12, ew2 G u h23, ew2 G u h34, ew1 G u h04.symm]⟩
    · by_cases h24 : G.Adj (u 2) (u 4)
      · by_cases h13 : G.Adj (u 1) (u 3)
        · by_cases h12 : G.Adj (u 1) (u 2)
          · by_cases h34 : G.Adj (u 3) (u 4)
            · by_cases h14 : G.Adj (u 1) (u 4)
              · by_cases h02 : G.Adj (u 0) (u 2)
                · exact absurd hE (few5 G u 0 1 0 2 1 2 1 3 1 4 2 4 3 4 (by decide) h01 h02 h12 h13 h14 h24 h34)
                · exact Or.inl ⟨5, ⟨by decide, ![0, 2, 3, 1, 4], by decide⟩, by
                    rw [cyc5, ew2 G u h02, ew2 G u h23, ew1 G u h13.symm, ew1 G u h14, ew2 G u (fun h => h04 h.symm)]⟩
              · by_cases h02 : G.Adj (u 0) (u 2)
                · exact Or.inl ⟨5, ⟨by decide, ![0, 2, 3, 1, 4], by decide⟩, by
                    rw [cyc5, ew1 G u h02, ew2 G u h23, ew1 G u h13.symm, ew2 G u h14, ew2 G u (fun h => h04 h.symm)]⟩
                · exact Or.inl ⟨5, ⟨by decide, ![0, 1, 4, 3, 2], by decide⟩, by
                    rw [cyc5, ew1 G u h01, ew2 G u h14, ew1 G u h34.symm, ew2 G u (fun h => h23 h.symm), ew2 G u (fun h => h02 h.symm)]⟩
            · exact Or.inl ⟨5, ⟨by decide, ![0, 1, 2, 3, 4], by decide⟩, by
                rw [cyc5, ew1 G u h01, ew1 G u h12, ew2 G u h23, ew2 G u h34, ew2 G u (fun h => h04 h.symm)]⟩
          · by_cases h34 : G.Adj (u 3) (u 4)
            · exact Or.inl ⟨5, ⟨by decide, ![0, 1, 2, 3, 4], by decide⟩, by
                rw [cyc5, ew1 G u h01, ew2 G u h12, ew2 G u h23, ew1 G u h34, ew2 G u (fun h => h04 h.symm)]⟩
            · by_cases h02 : G.Adj (u 0) (u 2)
              · exact Or.inl ⟨5, ⟨by decide, ![0, 2, 1, 3, 4], by decide⟩, by
                  rw [cyc5, ew1 G u h02, ew2 G u (fun h => h12 h.symm), ew1 G u h13, ew2 G u h34, ew2 G u (fun h => h04 h.symm)]⟩
              · exact Or.inl ⟨4, ⟨by decide, ![0, 2, 3, 4], by decide⟩, by
                  rw [cyc4, ew2 G u h02, ew2 G u h23, ew2 G u h34, ew2 G u (fun h => h04 h.symm)]⟩
        · exact Or.inl ⟨5, ⟨by decide, ![0, 1, 3, 2, 4], by decide⟩, by
            rw [cyc5, ew1 G u h01, ew2 G u h13, ew2 G u (fun h => h23 h.symm), ew1 G u h24, ew2 G u (fun h => h04 h.symm)]⟩
      · by_cases h03 : G.Adj (u 0) (u 3)
        · by_cases h13 : G.Adj (u 1) (u 3)
          · exact Or.inl ⟨5, ⟨by decide, ![0, 1, 3, 2, 4], by decide⟩, by
              rw [cyc5, ew1 G u h01, ew1 G u h13, ew2 G u (fun h => h23 h.symm), ew2 G u h24, ew2 G u (fun h => h04 h.symm)]⟩
          · by_cases h14 : G.Adj (u 1) (u 4)
            · by_cases h02 : G.Adj (u 0) (u 2)
              · exact Or.inl ⟨5, ⟨by decide, ![0, 2, 3, 1, 4], by decide⟩, by
                  rw [cyc5, ew1 G u h02, ew2 G u h23, ew2 G u (fun h => h13 h.symm), ew1 G u h14, ew2 G u (fun h => h04 h.symm)]⟩
              · exact Or.inl ⟨5, ⟨by decide, ![0, 2, 4, 1, 3], by decide⟩, by
                  rw [cyc5, ew2 G u h02, ew2 G u h24, ew1 G u h14.symm, ew2 G u h13, ew1 G u h03.symm]⟩
            · exact Or.inl ⟨4, ⟨by decide, ![1, 3, 2, 4], by decide⟩, by
                rw [cyc4, ew2 G u h13, ew2 G u (fun h => h23 h.symm), ew2 G u h24, ew2 G u (fun h => h14 h.symm)]⟩
        · exact Or.inl ⟨4, ⟨by decide, ![0, 3, 2, 4], by decide⟩, by
            rw [cyc4, ew2 G u h03, ew2 G u (fun h => h23 h.symm), ew2 G u h24, ew2 G u (fun h => h04 h.symm)]⟩

end
end K4D12
