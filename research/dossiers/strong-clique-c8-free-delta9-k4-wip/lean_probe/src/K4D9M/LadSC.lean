module

public import K4D10M.Ladder
public import K4D10M.LadE

/-!
K4D9M.LadSC — the ladder of K4D10M.Lad extended to n ≤ 15 for graphs with no cycle of length 8…15 (DESIGN_REST_NEON §4.1;
native, Neon review pending). `Psc m` is twice the bound: Lad.P m for m ≤ 13, then 78, 84 (U = 39, 42). In the
2-connected min-degree-≥4 case, Dirac gives a cycle of length 8 ≤ L ≤ m ≤ 15, excluded by hypothesis (for the strong-clique
graph: C8 from C8-freeness of G, L = 9…15 from K4D9S.SCC.sc_no_cyc).
-/

@[expose] public section
namespace K4D9M.LadSC
open SimpleGraph Finset K4D10M K4D10M.Lad

def Psc (m : ℕ) : ℕ := if m < 14 then P m else [78, 84].getD (m - 14) 0

theorem ar1 : ∀ m, m < 16 → 8 ≤ m → Psc (m - 1) + 6 ≤ Psc m := by decide
def chk2 : Bool := (List.range 16).all fun m => (List.range 16).all fun a => (List.range 16).all fun b =>
  !(decide (8 ≤ m) && decide (1 ≤ a) && decide (1 ≤ b) && decide (a + b = m)) || decide (Psc a + Psc b ≤ Psc m)
def chk3 : Bool := (List.range 16).all fun m => (List.range 16).all fun a => (List.range 16).all fun b =>
  !(decide (8 ≤ m) && decide (2 ≤ a) && decide (2 ≤ b) && decide (a + b = m + 1)) || decide (Psc a + Psc b ≤ Psc m)
theorem chk2_ok : chk2 = true := by decide
theorem chk3_ok : chk3 = true := by decide

theorem ar2 (m : ℕ) (hm : m < 16) (a : ℕ) (ha : a < 16) (b : ℕ) (hb : b < 16) (h8 : 8 ≤ m) (h1 : 1 ≤ a) (h2 : 1 ≤ b)
    (h : a + b = m) : Psc a + Psc b ≤ Psc m := by
  have := chk2_ok
  simp only [chk2, List.all_eq_true, List.mem_range] at this
  have := this m hm a ha b hb
  simp [h8, h1, h2, h] at this
  exact this
theorem ar3 (m : ℕ) (hm : m < 16) (a : ℕ) (ha : a < 16) (b : ℕ) (hb : b < 16) (h8 : 8 ≤ m) (h1 : 2 ≤ a) (h2 : 2 ≤ b)
    (h : a + b = m + 1) : Psc a + Psc b ≤ Psc m := by
  have := chk3_ok
  simp only [chk3, List.all_eq_true, List.mem_range] at this
  have := this m hm a ha b hb
  simp [h8, h1, h2, h] at this
  exact this

set_option linter.unusedSectionVars false
variable {W : Type*} [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]

/-- no cycle of length 8 … 15 in a 2-connected graph of min degree ≥ 4 on 8 … 15 vertices -/
theorem d2c_sc {X : Type*} [Fintype X] [DecidableEq X] (J : SimpleGraph X) [DecidableRel J.Adj]
    (hn8 : 8 ≤ Fintype.card X) (hn : Fintype.card X ≤ 15) (h2 : KGLow.IsTwoConnected J) (hδ : ∀ v, 4 ≤ J.degree v)
    (hnoc : ∀ L, 8 ≤ L → L ≤ 15 → ¬ cycleGraph L ⊑ J) : False := by
  obtain ⟨u, p, hp, hlen⟩ := KGLow.dirac_two_connected_cycle J h2 (s := 4) (by norm_num) hδ
  have hle := cycle_length_le hp
  exact hnoc p.length (by omega) (by omega) ((cycleGraph_isContained_iff (by omega)).2 ⟨u, p, hp, rfl⟩)

theorem lad_sc (hnoc : ∀ L, 8 ≤ L → L ≤ 15 → ¬ cycleGraph L ⊑ G) (hd7 : ∀ T : Finset W, T.card = 7 → pc G T ≤ 34) :
    ∀ m, ∀ S : Finset W, S.card = m → m ≤ 15 → pc G S ≤ Psc m := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro S hS hm
  rcases Nat.lt_or_ge m 7 with h7 | h7
  · have := pc_le G S
    simp only [Psc, P, show m < 14 by omega, h7, if_true]; rw [← hS]; exact this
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
      exact d2c_sc (G.induce (S : Set W)) (by omega) (by omega) h2 hdeg
        (fun L h8' h15 h => hnoc L h8' h15 (h.trans ⟨Copy.induce G _⟩))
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

/-- exterior component bound with the strong-clique ladder (index t = ⌊n/2⌋) -/
def hDsc (t : ℕ) : ℕ := [0, 3, 10, 17, 23, 30, 36, 42].getD t 42

theorem hDsc_superadd {a b : ℕ} (hab : a + b ≤ 7) : hDsc a + hDsc b ≤ hDsc (a + b) := by
  have hfin : ∀ x : Fin 8, ∀ y : Fin 8, x.1 + y.1 ≤ 7 → hDsc x.1 + hDsc y.1 ≤ hDsc (x.1 + y.1) := by decide
  exact hfin ⟨a, by omega⟩ ⟨b, by omega⟩ hab

theorem Psc_hDsc : ∀ n < 16, Psc n ≤ 2 * hDsc (n / 2) := by decide

theorem comp_edges_le_sc {X : Type*} [Fintype X] [DecidableEq X] (J : SimpleGraph X) [DecidableRel J.Adj]
    (hn : Fintype.card X ≤ 15) (hnoc : ∀ L, 8 ≤ L → L ≤ 15 → ¬ cycleGraph L ⊑ J)
    (hd7 : ∀ T : Finset X, T.card = 7 → (J.induce (T : Set X)).edgeFinset.card ≤ 17) :
    J.edgeFinset.card ≤ hDsc (Fintype.card X / 2) := by
  classical
  have hd7' : ∀ T : Finset X, T.card = 7 → pc J T ≤ 34 := fun T hT => by
    rw [pc_induce]; have := hd7 T hT; omega
  have hl := lad_sc J hnoc hd7' (Fintype.card X) Finset.univ (Finset.card_univ) hn
  rw [pc_univ] at hl
  have := Psc_hDsc (Fintype.card X) (by omega)
  omega

end K4D9M.LadSC
end
