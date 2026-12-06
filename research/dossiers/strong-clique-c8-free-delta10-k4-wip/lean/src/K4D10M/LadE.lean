module

public import K4D10M.Ladder

/-!
K4D10M.LadE — the ladder corollaries restated with Mathlib edge counts (native, Neon review pending).
`pc G S = 2 · |E(G[S])|`, so the hypothesis "every 7-set spans ≤ 17 edges" is stated with `(G.induce T).edgeFinset`.
-/

@[expose] public section
namespace K4D10M.Lad
open SimpleGraph Finset

set_option linter.unusedSectionVars false
variable {W : Type*} [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]

theorem pc_induce (S : Finset W) [Fintype (G.induce (S : Set W)).edgeSet] :
    pc G S = 2 * (G.induce (S : Set W)).edgeFinset.card := by
  classical
  have hb : pc G S = pc (G.induce (S : Set W)) Finset.univ := by
    unfold pc
    symm
    refine Finset.card_bij (fun p _ => (p.1.1, p.2.1)) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨a.2, b.2⟩, hp⟩
    · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h
      simp only [Prod.mk.injEq] at h
      rw [Subtype.ext h.1, Subtype.ext h.2]
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      exact ⟨(⟨a, hp.1.1⟩, ⟨b, hp.1.2⟩), by simpa using hp.2, rfl⟩
  rw [hb]
  convert pc_univ (G.induce (S : Set W)) using 3
  ext e; simp

/-- LADDER, edge form: C8-free, every 7-set spans ≤ 17 edges, |S| ≤ 13 ⇒ e(G[S]) ≤ U(|S|) = P(|S|)/2 -/
theorem lad_edges (hfree : ¬ cycleGraph 8 ⊑ G)
    (hd7 : ∀ T : Finset W, T.card = 7 → (G.induce (T : Set W)).edgeFinset.card ≤ 17)
    (S : Finset W) (hS : S.card ≤ 13) : 2 * (G.induce (S : Set W)).edgeFinset.card ≤ P S.card := by
  classical
  have hd7' : ∀ T : Finset W, T.card = 7 → pc G T ≤ 34 := fun T hT => by
    rw [pc_induce]; have := hd7 T hT; omega
  have := lad G hfree hd7' S.card S rfl hS
  rw [pc_induce] at this
  convert this using 3

/-- (1,6), edge form -/
theorem cor13_edges [Fintype W] (hfree : ¬ cycleGraph 8 ⊑ G)
    (hd7 : ∀ T : Finset W, T.card = 7 → (G.induce (T : Set W)).edgeFinset.card ≤ 17)
    (h13 : Fintype.card W = 13) : G.edgeFinset.card ≤ 36 := by
  classical
  refine cor13 G hfree (fun T hT => ?_) h13
  rw [pc_induce]; have := hd7 T hT; omega

/-- (0,7), edge form -/
theorem cor1415_edges [Fintype W] (hfree : ¬ cycleGraph 8 ⊑ G)
    (hd7 : ∀ T : Finset W, T.card = 7 → (G.induce (T : Set W)).edgeFinset.card ≤ 17)
    (h14 : 14 ≤ Fintype.card W) (h15 : Fintype.card W ≤ 15) : G.edgeFinset.card ≤ 49 := by
  classical
  refine cor1415 G hfree (fun T hT => ?_) h14 h15
  rw [pc_induce]; have := hd7 T hT; omega

end K4D10M.Lad
end
