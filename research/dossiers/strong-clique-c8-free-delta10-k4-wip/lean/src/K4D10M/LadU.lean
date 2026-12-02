module

public import K4D10M.LadE

/-!
K4D10M.LadU — the (2,5) uniqueness from the ladder (native, Neon review pending). A C8-free graph on 11 vertices in which
every 7-set spans ≤ 17 edges and which has ≥ 30 edges is K6·K6: two 6-cliques A, B sharing one vertex v, A ∪ B = V,
and no edges between A − v and B − v. (In the ladder case split at m = 11 only the cut-vertex split 6 + 6 reaches 60.)
-/

@[expose] public section
namespace K4D10M.Lad
open SimpleGraph Finset

def chkD : Bool := (List.range 11).all fun a => (List.range 11).all fun b =>
  !(decide (1 ≤ a) && decide (1 ≤ b) && decide (a + b = 11)) || decide (P a + P b < 60)
def chkC : Bool := (List.range 11).all fun a => (List.range 11).all fun b =>
  !(decide (2 ≤ a) && decide (2 ≤ b) && decide (a + b = 12)) ||
    (decide (P a + P b ≤ 60) && (!decide (P a + P b = 60) || (decide (a = 6) && decide (b = 6))))
theorem chkD_ok : chkD = true := by decide
theorem chkC_ok : chkC = true := by decide

theorem arD (a b : ℕ) (ha : a < 11) (hb : b < 11) (h1 : 1 ≤ a) (h2 : 1 ≤ b) (h : a + b = 11) : P a + P b < 60 := by
  have := chkD_ok
  simp only [chkD, List.all_eq_true, List.mem_range] at this
  have := this a ha b hb
  simp [h1, h2, h] at this
  exact this

theorem arC (a b : ℕ) (ha : a < 11) (hb : b < 11) (h1 : 2 ≤ a) (h2 : 2 ≤ b) (h : a + b = 12) :
    P a + P b ≤ 60 ∧ (P a + P b = 60 → a = 6 ∧ b = 6) := by
  have := chkC_ok
  simp only [chkC, List.all_eq_true, List.mem_range] at this
  have := this a ha b hb
  simp [h1, h2, h] at this
  exact ⟨this.1, fun e => this.2.resolve_left (not_not.2 e)⟩

set_option linter.unusedSectionVars false
variable {W : Type*} [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]

theorem complete_of_pc (A : Finset W) (h : A.card * A.card - A.card ≤ pc G A) :
    ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y := by
  intro x hx y hy hxy
  have hsub : (A ×ˢ A).filter (fun p => G.Adj p.1 p.2) ⊆ A.offDiag := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    exact Finset.mem_offDiag.2 ⟨hp.1.1, hp.1.2, G.ne_of_adj hp.2⟩
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.offDiag_card]; exact h)
  have hm : (x, y) ∈ A.offDiag := Finset.mem_offDiag.2 ⟨hx, hy, hxy⟩
  rw [← heq] at hm
  exact (Finset.mem_filter.1 hm).2

theorem k6k6 [Fintype W] (hfree : ¬ cycleGraph 8 ⊑ G)
    (hd7 : ∀ T : Finset W, T.card = 7 → (G.induce (T : Set W)).edgeFinset.card ≤ 17)
    (h11 : Fintype.card W = 11) (he : 30 ≤ G.edgeFinset.card) :
    ∃ v : W, ∃ A B : Finset W, A ∩ B = {v} ∧ A ∪ B = Finset.univ ∧ A.card = 6 ∧ B.card = 6 ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y) ∧ (∀ x ∈ B, ∀ y ∈ B, x ≠ y → G.Adj x y) ∧
      (∀ x ∈ A, ∀ y ∈ B, x ≠ v → y ≠ v → ¬ G.Adj x y) := by
  classical
  have hd7' : ∀ T : Finset W, T.card = 7 → pc G T ≤ 34 := fun T hT => by
    rw [pc_induce]; have := hd7 T hT; omega
  have hlad := lad G hfree hd7'
  set S : Finset W := Finset.univ
  have hS : S.card = 11 := by rw [Finset.card_univ, h11]
  have hpc : 60 ≤ pc G S := by rw [pc_univ]; omega
  by_cases hlow : ∃ v ∈ S, dS G v S ≤ 3
  · exfalso
    obtain ⟨v, hv, hd⟩ := hlow
    have h1 := pc_erase G S v
    have h2 := hlad 10 (S.erase v) (by rw [Finset.card_erase_of_mem hv, hS]) (by omega)
    simp [P] at h2
    omega
  push Not at hlow
  by_cases hc : Conn G S
  · by_cases hcv : ∀ v ∈ S, Conn G (S.erase v)
    · exfalso
      have h2 := two_conn G S (by omega) hc hcv
      have hdeg : ∀ v : (S : Set W), 4 ≤ (G.induce (S : Set W)).degree v := by
        intro v
        have := deg_induce G S v
        have := hlow v.1 v.2
        omega
      have hcard : Fintype.card (S : Set W) = 11 := by simp [hS]
      exact hfree ((d2cW (G.induce (S : Set W)) (by omega) (by omega) h2 hdeg).trans ⟨Copy.induce G _⟩)
    · push Not at hcv
      obtain ⟨v, hv, hnc⟩ := hcv
      obtain ⟨A0, B0, hA0, hB0, hAn, hBn, hcard, hedge, hdisj, hcov⟩ := split_of_not_conn G (S.erase v) hnc
      have hvA : v ∉ A0 := fun h => by simpa using hA0 h
      have hvB : v ∉ B0 := fun h => by simpa using hB0 h
      have hse : (S.erase v).card = 10 := by rw [Finset.card_erase_of_mem hv, hS]
      have hsplit := pc_split G S (insert v A0) (insert v B0)
        (Finset.insert_subset hv (hA0.trans (Finset.erase_subset _ _)))
        (Finset.insert_subset hv (hB0.trans (Finset.erase_subset _ _))) (by
          intro a ha b hb hab
          by_cases hav : a = v
          · subst hav
            have hb' : b ∈ S.erase a := Finset.mem_erase.2 ⟨fun h => G.ne_of_adj hab h.symm, hb⟩
            rcases hcov b hb' with h | h
            · left; exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem h⟩
            · right; exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem h⟩
          · by_cases hbv : b = v
            · subst hbv
              have ha' : a ∈ S.erase b := Finset.mem_erase.2 ⟨hav, ha⟩
              rcases hcov a ha' with h | h
              · left; exact ⟨Finset.mem_insert_of_mem h, Finset.mem_insert_self _ _⟩
              · right; exact ⟨Finset.mem_insert_of_mem h, Finset.mem_insert_self _ _⟩
            · rcases hedge a (Finset.mem_erase.2 ⟨hav, ha⟩) b (Finset.mem_erase.2 ⟨hbv, hb⟩) hab with h | h
              · left; exact ⟨Finset.mem_insert_of_mem h.1, Finset.mem_insert_of_mem h.2⟩
              · right; exact ⟨Finset.mem_insert_of_mem h.1, Finset.mem_insert_of_mem h.2⟩)
      have ca := Finset.card_insert_of_notMem hvA
      have cb := Finset.card_insert_of_notMem hvB
      have pa := Finset.card_pos.2 hAn
      have pb := Finset.card_pos.2 hBn
      have hA := hlad (A0.card + 1) (insert v A0) ca (by omega)
      have hB := hlad (B0.card + 1) (insert v B0) cb (by omega)
      obtain ⟨c1, c2⟩ := arC (A0.card + 1) (B0.card + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      have h6 := c2 (by omega)
      have hA6 : (insert v A0).card = 6 := by omega
      have hB6 : (insert v B0).card = 6 := by omega
      have pA : P 6 = 30 := by decide
      rw [h6.1, pA] at hA
      rw [h6.2, pA] at hB
      refine ⟨v, insert v A0, insert v B0, ?_, ?_, hA6, hB6, complete_of_pc G _ (by rw [hA6]; omega),
        complete_of_pc G _ (by rw [hB6]; omega), ?_⟩
      · ext z
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨h1 | h1, h2 | h2⟩
          · exact h1
          · exact h1
          · exact h2
          · exact absurd h2 (Finset.disjoint_left.1 hdisj h1)
        · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
      · ext z
        simp only [Finset.mem_union, Finset.mem_insert]
        refine iff_of_true ?_ (Finset.mem_univ _)
        by_cases hz : z = v
        · exact Or.inl (Or.inl hz)
        · rcases hcov z (Finset.mem_erase.2 ⟨hz, Finset.mem_univ _⟩) with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inr h)
      · intro x hx y hy hxv hyv hxy
        have hx' : x ∈ A0 := by simpa [hxv] using hx
        have hy' : y ∈ B0 := by simpa [hyv] using hy
        rcases hedge x (hA0 hx') y (hB0 hy') hxy with h | h
        · exact Finset.disjoint_left.1 hdisj h.2 hy'
        · exact Finset.disjoint_left.1 hdisj hx' h.1
  · exfalso
    obtain ⟨A, B, hA, hB, hAn, hBn, hcard, hedge, _, _⟩ := split_of_not_conn G S hc
    have hsplit := pc_split G S A B hA hB hedge
    have pa := Finset.card_pos.2 hAn
    have pb := Finset.card_pos.2 hBn
    have h1 := hlad A.card A rfl (by omega)
    have h2 := hlad B.card B rfl (by omega)
    have := arD A.card B.card (by omega) (by omega) (by omega) (by omega) (by omega)
    omega

end K4D10M.Lad
end
