module

public import K4D10M.LadA
public import K4D10M.DW

/-!
K4D10M.Ladder — LADDER2 as a Lean induction, n ≤ 13 (native, Neon review pending).
`P m` is twice the ladder bound U(m): m(m−1) for m ≤ 6, 34 at 7 (dense-freeness), then 40, 46, 52, 60, 66, 72 for 8…13
(U = 20, 23, 26, 30, 33, 36). For a C8-free graph in which every 7-set spans ≤ 17 edges, every vertex set S with
|S| ≤ 13 spans ≤ U(|S|) edges. Cases: a vertex of degree ≤ 3 in S (delete it); S disconnected (split); a cut vertex
(split with the cut vertex on both sides); otherwise G[S] is 2-connected with min degree ≥ 4 and d2cW gives a C8.
-/

@[expose] public section
namespace K4D10M.Lad
open SimpleGraph Finset

def P (m : ℕ) : ℕ := if m < 7 then m * m - m else [34, 40, 46, 52, 60, 66, 72].getD (m - 7) 0

theorem ar1 : ∀ m, m < 14 → 8 ≤ m → P (m - 1) + 6 ≤ P m := by decide
def chk2 : Bool := (List.range 14).all fun m => (List.range 14).all fun a => (List.range 14).all fun b =>
  !(decide (8 ≤ m) && decide (1 ≤ a) && decide (1 ≤ b) && decide (a + b = m)) || decide (P a + P b ≤ P m)
def chk3 : Bool := (List.range 14).all fun m => (List.range 14).all fun a => (List.range 14).all fun b =>
  !(decide (8 ≤ m) && decide (2 ≤ a) && decide (2 ≤ b) && decide (a + b = m + 1)) || decide (P a + P b ≤ P m)
theorem chk2_ok : chk2 = true := by decide
theorem chk3_ok : chk3 = true := by decide

theorem ar2 (m : ℕ) (hm : m < 14) (a : ℕ) (ha : a < 14) (b : ℕ) (hb : b < 14) (h8 : 8 ≤ m) (h1 : 1 ≤ a) (h2 : 1 ≤ b)
    (h : a + b = m) : P a + P b ≤ P m := by
  have := chk2_ok
  simp only [chk2, List.all_eq_true, List.mem_range] at this
  have := this m hm a ha b hb
  simp [h8, h1, h2, h] at this
  exact this
theorem ar3 (m : ℕ) (hm : m < 14) (a : ℕ) (ha : a < 14) (b : ℕ) (hb : b < 14) (h8 : 8 ≤ m) (h1 : 2 ≤ a) (h2 : 2 ≤ b)
    (h : a + b = m + 1) : P a + P b ≤ P m := by
  have := chk3_ok
  simp only [chk3, List.all_eq_true, List.mem_range] at this
  have := this m hm a ha b hb
  simp [h8, h1, h2, h] at this
  exact this

set_option linter.unusedSectionVars false
variable {W : Type*} [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]

theorem deg_induce (S : Finset W) (v : (S : Set W)) [Fintype ((G.induce (S : Set W)).neighborSet v)] :
    dS G v.1 S ≤ (G.induce (S : Set W)).degree v := by
  classical
  unfold dS
  rw [← card_neighborFinset_eq_degree]
  refine Finset.card_le_card_of_injOn (fun w => if h : w ∈ S then (⟨w, h⟩ : (S : Set W)) else v) ?_ ?_
  · intro w hw
    have hw' := Finset.mem_filter.1 hw
    simp only [hw'.1, dite_true, Finset.mem_coe, mem_neighborFinset]
    exact hw'.2
  · intro a ha b hb h
    have ha' := (Finset.mem_filter.1 ha).1
    have hb' := (Finset.mem_filter.1 hb).1
    simp only [ha', hb', dite_true] at h
    exact congrArg Subtype.val h

theorem two_conn (S : Finset W) (h3 : 3 ≤ S.card) (hc : Conn G S) (hcv : ∀ v ∈ S, Conn G (S.erase v)) :
    KGLow.IsTwoConnected (G.induce (S : Set W)) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using h3
  · obtain ⟨x, hx⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
    refine (connected_iff _).2 ⟨?_, ⟨⟨x, hx⟩⟩⟩
    exact pre_of_conn G _ Subtype.val Subtype.val_injective (fun a b h => h) S
      (fun w hw => ⟨⟨w, hw⟩, rfl⟩) (fun a => a.2) hc
  · intro v
    refine pre_of_conn G _ (fun x => x.1.1) (fun a b h => Subtype.ext (Subtype.ext h)) (fun a b h => h)
      (S.erase v.1) (fun w hw => ⟨⟨⟨w, Finset.mem_of_mem_erase hw⟩, fun h => Finset.ne_of_mem_erase hw
        (congrArg Subtype.val h)⟩, rfl⟩) (fun a => Finset.mem_erase.2 ⟨fun h => a.2 (Subtype.ext h), a.1.2⟩)
      (hcv v.1 v.2)

theorem lad (hfree : ¬ cycleGraph 8 ⊑ G) (hd7 : ∀ T : Finset W, T.card = 7 → pc G T ≤ 34) :
    ∀ m, ∀ S : Finset W, S.card = m → m ≤ 13 → pc G S ≤ P m := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro S hS hm
  rcases Nat.lt_or_ge m 7 with h7 | h7
  · have := pc_le G S
    simp only [P, h7, if_true]; rw [← hS]; exact this
  rcases Nat.lt_or_ge m 8 with h8 | h8
  · have : m = 7 := by omega
    subst this; exact hd7 S hS
  by_cases hlow : ∃ v ∈ S, dS G v S ≤ 3
  · obtain ⟨v, hv, hd⟩ := hlow
    have h1 := pc_erase G S v
    have h2 := ih (m - 1) (by omega) (S.erase v) (by rw [Finset.card_erase_of_mem hv, hS]) (by omega)
    have h3 := ar1 m (by omega) h8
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
      have hcard : Fintype.card (S : Set W) = m := by simp [hS]
      exact hfree ((d2cW (G.induce (S : Set W)) (by omega) (by omega) h2 hdeg).trans ⟨Copy.induce G _⟩)
    · push Not at hcv
      obtain ⟨v, hv, hnc⟩ := hcv
      obtain ⟨A0, B0, hA0, hB0, hAn, hBn, hcard, hedge, _, hcov⟩ := split_of_not_conn G (S.erase v) hnc
      have hvA : v ∉ A0 := fun h => by simpa using hA0 h
      have hvB : v ∉ B0 := fun h => by simpa using hB0 h
      have hse : (S.erase v).card = m - 1 := by rw [Finset.card_erase_of_mem hv, hS]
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
      have hA := ih (A0.card + 1) (by omega) (insert v A0) ca (by omega)
      have hB := ih (B0.card + 1) (by omega) (insert v B0) cb (by omega)
      have := ar3 m (by omega) (A0.card + 1) (by omega) (B0.card + 1) (by omega) h8 (by omega) (by omega) (by omega)
      omega
  · obtain ⟨A, B, hA, hB, hAn, hBn, hcard, hedge, _, _⟩ := split_of_not_conn G S hc
    have hsplit := pc_split G S A B hA hB hedge
    have pa := Finset.card_pos.2 hAn
    have pb := Finset.card_pos.2 hBn
    have h1 := ih A.card (by omega) A rfl (by omega)
    have h2 := ih B.card (by omega) B rfl (by omega)
    have := ar2 m (by omega) A.card (by omega) B.card (by omega) h8 (by omega) (by omega) (by omega)
    omega

theorem pc_univ [Fintype W] : pc G Finset.univ = 2 * G.edgeFinset.card := by
  rw [pc_eq_sum, ← sum_degrees_eq_twice_card_edges]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  unfold dS
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]

/-- (1,6): a C8-free, 7-set-sparse graph on 13 vertices has at most 36 edges -/
theorem cor13 [Fintype W] (hfree : ¬ cycleGraph 8 ⊑ G) (hd7 : ∀ T : Finset W, T.card = 7 → pc G T ≤ 34)
    (h13 : Fintype.card W = 13) : G.edgeFinset.card ≤ 36 := by
  have := lad G hfree hd7 13 Finset.univ (by rw [Finset.card_univ, h13]) le_rfl
  rw [pc_univ] at this
  simp [P] at this
  omega

/-- (0,7): a C8-free, 7-set-sparse graph on 14 or 15 vertices has at most 49 edges (min-degree deletion + LAD(13)) -/
theorem cor1415 [Fintype W] (hfree : ¬ cycleGraph 8 ⊑ G) (hd7 : ∀ T : Finset W, T.card = 7 → pc G T ≤ 34)
    (h14 : 14 ≤ Fintype.card W) (h15 : Fintype.card W ≤ 15) : G.edgeFinset.card ≤ 49 := by
  classical
  have h13 : ∀ S : Finset W, S.card = 13 → pc G S ≤ 72 := fun S hS => by
    have := lad G hfree hd7 13 S hS le_rfl; simpa [P] using this
  have h14' : ∀ S : Finset W, S.card = 14 → pc G S ≤ 84 := by
    intro S hS
    obtain ⟨v, hv, hlow⟩ := exists_low G S (Finset.card_pos.1 (by omega))
    have e1 := pc_erase G S v
    have e2 := h13 (S.erase v) (by rw [Finset.card_erase_of_mem hv, hS])
    rw [hS] at hlow
    omega
  have key : pc G Finset.univ ≤ 98 := by
    rcases Nat.lt_or_ge (Fintype.card W) 15 with h | h
    · have := h14' Finset.univ (by rw [Finset.card_univ]; omega); omega
    · obtain ⟨v, hv, hlow⟩ := exists_low G Finset.univ (Finset.card_pos.1 (by rw [Finset.card_univ]; omega))
      have e1 := pc_erase G Finset.univ v
      have e2 := h14' (Finset.univ.erase v) (by rw [Finset.card_erase_of_mem hv, Finset.card_univ]; omega)
      rw [Finset.card_univ, show Fintype.card W = 15 by omega] at hlow
      omega
  rw [pc_univ] at key
  omega

end K4D10M.Lad
end
