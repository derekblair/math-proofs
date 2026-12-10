module

public import K4D11.Ex9_24
public import KGLow.Woodall_Thm4
public import KGLow.Woodall_Dirac
public import KGLow.Woodall_WeakPancyclic
public import KGLow.Woodall_List

/-!
  `K4D11.Ex11_34`: the **(2,5) component bound** of `PROOF_K4D11.md` §5: a `C₈`-free graph on 10 or
  11 vertices has `≤ 34` edges (10: weak pancyclicity + Erdős–Gallai give `≤ 31`; 11: a vertex of
  degree `≤ 3` reduces to 10, so `δ ≥ 4`; a separating vertex leaves two sides of `≥ 5` vertices,
  `≤ 31` edges, so the graph is 2-connected and Dirac gives a cycle of length `≥ 8`).
  Native, Neon review pending.
-/

namespace K4D11

open SimpleGraph KGen KGLow K4D12

-- keep lint logs (which embed the absolute source path) out of the .olean, so cold replay is byte-identical
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

@[expose] public section

set_option linter.unusedSectionVars false

variable {X : Type*} [Fintype X] [DecidableEq X]

lemma no_long_cycle (F : SimpleGraph X) [DecidableRel F.Adj] (hn : 3 ≤ Fintype.card X)
    (he : Fintype.card X * Fintype.card X / 4 < F.edgeFinset.card)
    (hC8 : ¬ ∃ (u : X) (p : F.Walk u u), p.IsCycle ∧ p.length = 8) :
    ¬ ∃ (u : X) (p : F.Walk u u), p.IsCycle ∧ 8 ≤ p.length := by
  rintro ⟨u, p, hp, hl⟩
  exact hC8 (pancyclic_le_cycle_of_edges_gt F hn he ⟨u, p, hp, rfl⟩ (by decide : 3 ≤ 8) hl)

/-- 10 vertices: `≤ 31` edges. -/
theorem c8free_10_le_31 (F : SimpleGraph X) [DecidableRel F.Adj] (hn : Fintype.card X = 10)
    (hC8 : ¬ ∃ (u : X) (p : F.Walk u u), p.IsCycle ∧ p.length = 8) :
    F.edgeFinset.card ≤ 31 := by
  by_contra h
  have := erdos_gallai_cycle_edges_le F (d := 8) (by decide) (by omega)
    (no_long_cycle F (by omega) (by rw [hn]; omega) hC8)
  rw [hn] at this
  omega

lemma eS_le_choose (F : SimpleGraph X) [DecidableRel F.Adj] (S : Finset X) :
    eS F S ≤ S.card.choose 2 := by
  rw [← eS_eq]
  have := (F.induce (S : Set X)).card_edgeFinset_le_card_choose_two
  rwa [card_coe_finset] at this

/-- Two covering sides with no crossing edge bound the edge count. -/
lemma edges_le_two_sides (F : SimpleGraph X) [DecidableRel F.Adj] (P Q : Finset X)
    (hside : ∀ a b, F.Adj a b → (a ∈ P ∧ b ∈ P) ∨ (a ∈ Q ∧ b ∈ Q)) :
    F.edgeFinset.card ≤ P.card.choose 2 + Q.card.choose 2 := by
  have hsub : F.edgeFinset ⊆ (F.edgeFinset.filter fun e => e.toFinset ⊆ P) ∪
      (F.edgeFinset.filter fun e => e.toFinset ⊆ Q) := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : F.Adj a b := (F.mem_edgeFinset).mp he
      rcases hside a b hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, fun w hw => ?_⟩)
        rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hw) with rfl | rfl <;> assumption
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, fun w hw => ?_⟩)
        rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hw) with rfl | rfl <;> assumption
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 := eS_le_choose F P
  have h3 := eS_le_choose F Q
  unfold eS at h2 h3
  omega

lemma side_card (F : SimpleGraph X) [DecidableRel F.Adj] (P : Finset X) {u : X} (hu : u ∈ P)
    (hN : ∀ z, F.Adj u z → z ∈ P) : F.degree u + 1 ≤ P.card := by
  have hsub : insert u (F.neighborFinset u) ⊆ P := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hu
    · exact hN z ((F.mem_neighborFinset u z).mp hz)
  have := Finset.card_le_card hsub
  rwa [Finset.card_insert_of_notMem (fun h => F.irrefl ((F.mem_neighborFinset u u).mp h)),
    F.card_neighborFinset_eq_degree] at this

/-- **(2,5) component bound.** -/
theorem c8free_10_11_le_34 (F : SimpleGraph X) [DecidableRel F.Adj]
    (hn : Fintype.card X = 10 ∨ Fintype.card X = 11)
    (hC8 : ¬ ∃ (u : X) (p : F.Walk u u), p.IsCycle ∧ p.length = 8) :
    F.edgeFinset.card ≤ 34 := by
  rcases hn with h10 | h11
  · have := c8free_10_le_31 F h10 hC8; omega
  by_contra hgt
  push Not at hgt
  have hlift : ∀ v : X, ¬ ∃ (u : {x : X | x ≠ v}) (p : (F.induce {x : X | x ≠ v}).Walk u u),
      p.IsCycle ∧ p.length = 8 := fun v ⟨u, p, hp, hl⟩ => by
    obtain ⟨u', q, hq, hql⟩ := isCycle_induce_of_subset hp
    exact hC8 ⟨u', q, hq, hql.trans hl⟩
  -- minimum degree `≥ 4`
  have hδ : ∀ v : X, 4 ≤ F.degree v := by
    intro v
    by_contra hv
    have hs := card_edgeFinset_induce_ne F v
    have := c8free_10_le_31 (F.induce {x : X | x ≠ v}) (by rw [card_subtype_ne', h11]) (hlift v)
    omega
  -- every `F - v` is preconnected
  have hpre : ∀ v : X, (F.induce {x : X | x ≠ v}).Preconnected := by
    intro v
    by_contra hnot
    simp only [SimpleGraph.Preconnected, not_forall] at hnot
    obtain ⟨⟨u, hu⟩, ⟨w, hw⟩, huw⟩ := hnot
    let F' := F.induce {x : X | x ≠ v}
    let R : X → Prop := fun z => ∃ hz : z ≠ v, F'.Reachable ⟨u, hu⟩ ⟨z, hz⟩
    let P : Finset X := insert v (Finset.univ.filter R)
    let Q : Finset X := Finset.univ.filter fun z => ¬ R z
    have hR_adj : ∀ a b, F.Adj a b → R a → b ≠ v → R b := fun a b hab ⟨ha, hra⟩ hb =>
      ⟨hb, hra.trans (SimpleGraph.Adj.reachable (G := F') (u := ⟨a, ha⟩) (v := ⟨b, hb⟩) hab)⟩
    have hside : ∀ a b, F.Adj a b → (a ∈ P ∧ b ∈ P) ∨ (a ∈ Q ∧ b ∈ Q) := by
      intro a b hab
      simp only [P, Q, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hav : a = v
      · subst hav
        by_cases hrb : R b
        · exact Or.inl ⟨Or.inl rfl, Or.inr hrb⟩
        · exact Or.inr ⟨fun ⟨h, _⟩ => h rfl, hrb⟩
      by_cases hbv : b = v
      · subst hbv
        by_cases hra : R a
        · exact Or.inl ⟨Or.inr hra, Or.inl rfl⟩
        · exact Or.inr ⟨hra, fun ⟨h, _⟩ => h rfl⟩
      by_cases hra : R a
      · exact Or.inl ⟨Or.inr hra, Or.inr (hR_adj a b hab hra hbv)⟩
      · exact Or.inr ⟨hra, fun hrb => hra (hR_adj b a hab.symm hrb hav)⟩
    have hPQ := edges_le_two_sides F P Q hside
    have hRu : R u := ⟨hu, SimpleGraph.Reachable.refl _⟩
    have hRw : ¬ R w := fun ⟨_, h⟩ => huw h
    have huP : u ∈ P := Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRu⟩)
    have hwQ : w ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRw⟩
    have hp5 := side_card F P huP fun z hz => by
      by_cases hzv : z = v
      · exact hzv ▸ Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR_adj u z hz hRu hzv⟩)
    have hq5 := side_card F Q hwQ fun z hz => by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hrz => hRw ?_⟩
      exact hR_adj z w hz.symm hrz hw
    have hcover : P.card + Q.card ≤ 12 := by
      have hu' : (Finset.univ.filter R).card + Q.card = 11 := by
        rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, h11]
      have : P.card ≤ (Finset.univ.filter R).card + 1 := Finset.card_insert_le v _
      omega
    have hdu := hδ u
    have hdw := hδ w
    have hc : ∀ p q : ℕ, 5 ≤ p → 5 ≤ q → p + q ≤ 12 → p.choose 2 + q.choose 2 ≤ 31 := by
      intro p q hp hq hpq
      have hp7 : p ≤ 7 := by omega
      have hq7 : q ≤ 7 := by omega
      rcases (by omega : p = 5 ∨ p = 6 ∨ p = 7) with rfl | rfl | rfl <;>
        rcases (by omega : q = 5 ∨ q = 6 ∨ q = 7) with rfl | rfl | rfl <;>
        first | omega | decide
    have := hc P.card Q.card (by omega) (by omega) hcover
    omega
  have hne : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  have hconn : F.Connected := by
    refine ⟨fun a b => ?_⟩
    by_cases hab : a = b
    · exact hab ▸ SimpleGraph.Reachable.refl a
    obtain ⟨v, hva, hvb⟩ : ∃ v, v ≠ a ∧ v ≠ b := by
      by_contra hno
      push Not at hno
      have hsub : (Finset.univ : Finset X) ⊆ {a, b} := fun v _ => by
        by_cases h : v = a
        · simp [h]
        · simp [hno v h]
      have := (Finset.card_le_card hsub).trans (Finset.card_le_two)
      rw [Finset.card_univ, h11] at this
      omega
    have hr := hpre v (⟨a, hva.symm⟩ : {x : X | x ≠ v}) ⟨b, hvb.symm⟩
    exact hr.map (SimpleGraph.Embedding.induce {x : X | x ≠ v}).toHom
  have h2c : IsTwoConnected F := ⟨by omega, hconn, hpre⟩
  obtain ⟨u, p, hp, hl⟩ := dirac_two_connected_cycle F h2c (s := 4) (by decide) hδ
  rw [h11] at hl
  exact no_long_cycle F (by omega) (by rw [h11]; omega) hC8 ⟨u, p, hp, by omega⟩

end
end K4D11
