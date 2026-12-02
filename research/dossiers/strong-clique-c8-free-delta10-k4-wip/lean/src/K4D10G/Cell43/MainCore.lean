module

public import K4D10G.Cell43.K7
public import K4D10G.Cell43.CloseLow

/-!
K4D10G.Cell43.MainCore — the (4,3) cell at Δ = 10 from the three shape closers (bridge item B5; native, Neon review
pending). `cell43_core`: C₈-free G, Δ(G) ≤ 10, C a strong clique, |U| = 4, T(U) = compHalfSum(H, U) = 3 give
|C| ≤ 49, given the closers `C7` (7-vertex Q, 13 ≤ e ≤ 17), `C6` (6-vertex Q) and `C8` (K5 + K3) as hypotheses;
`K4D10G.Cell43.Main` discharges them with `close7`, `close6`, `close8`.
Case split: e(H − U) ≤ 12 (`closeLow`, empty residuals), ≥ 18 (`k7c_cell`), else `comp_shape`.
-/

@[expose] public section
namespace K4D10G.Cell43
open SimpleGraph KGen K4D10C K4D10M K4D10G

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem pr_inj : ∀ p < 21, ∀ p' < 21, pr p = pr p' → p = p' := by decide

theorem pr6_inj : ∀ p < 15, ∀ p' < 15, pr6 p = pr6 p' → p = p' := by decide

theorem cell43_core (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 10) (U : Finset V) (hU : U.card = 4)
    (hT : compHalfSum (edgeInducedGraph G C hC.1) U = 3)
    (C7 : ∀ (uu e : Nat → V) (cq : List (Nat × Nat)) (r E : Nat), r < 11 → 13 ≤ E → E ≤ 17 →
      @HypJ V _ _ G (edgeInducedGraph G C hC.1) _ (Classical.decRel _) uu e 7 cq (REPS.getD r [])
        (44 + (REPS.getD r []).length - E) →
      popc 21 (@qmOf V (edgeInducedGraph G C hC.1) (Classical.decRel _) e) = E →
      (∀ a < 7, ∃ b < 7, (edgeInducedGraph G C hC.1).Adj (e a) (e b)) → False)
    (C6 : ∀ (uu e : Nat → V) (cq : List (Nat × Nat)) (r E : Nat), r < 11 → 13 ≤ E → E ≤ 15 →
      @HypJ V _ _ G (edgeInducedGraph G C hC.1) _ (Classical.decRel _) uu e 6 cq (REPS.getD r [])
        (44 + (REPS.getD r []).length - E) →
      popc 15 (@qm6Of V (edgeInducedGraph G C hC.1) (Classical.decRel _) e) = E → False)
    (C8 : ∀ (uu e : Nat → V) (r : Nat), r < 11 →
      @HypJ V _ _ G (edgeInducedGraph G C hC.1) _ (Classical.decRel _) uu e 8 K53 (REPS.getD r [])
        (44 + (REPS.getD r []).length - 13) → False) :
    C.card ≤ 49 := by
  let _ : DecidableRel (edgeInducedGraph G C hC.1).Adj := Classical.decRel _
  by_contra hlt
  push Not at hlt
  have hloop : ∀ v, s(v, v) ∉ C := fun v h => G.loopless.irrefl _ (hC.1 _ h)
  set E := (C.filter fun e => ∀ v ∈ e, v ∉ U).card with hEdef
  obtain ⟨uu, uinj, huU, hUu⟩ := label U 4 hU (by decide)
  have hacct := acct G C hC.1 U uu huU hUu
  have hF6 := Fof6_le (pat G uu)
  have H0 : HypJ G (edgeInducedGraph G C hC.1) uu uu 0 [] (Fof6 (pat G uu)) (44 + (Fof6 (pat G uu)).length - E) :=
    ⟨sc_of G C hC, free_of G hC8, hdeg, fun x hx y hy h => uinj x hx y hy h,
      fun a ha => absurd ha (Nat.not_lt_zero _), fun x _ a ha => absurd ha (Nat.not_lt_zero _),
      gU_of G uu, fun a ha => absurd ha (Nat.not_lt_zero _), fun p hp => absurd hp List.not_mem_nil,
      Fdeg_of G uu, by omega⟩
  obtain ⟨r, hr, s, hs, hlr, hFr⟩ := pattern_rep G uu
  obtain ⟨hσ, hσi⟩ := S4_ok s hs
  have RU : ∀ {e : Nat → V} {q : Nat} {cq : List (Nat × Nat)},
      HypJ G (edgeInducedGraph G C hC.1) uu e q cq (Fof6 (pat G uu)) (44 + (Fof6 (pat G uu)).length - E) →
      HypJ G (edgeInducedGraph G C hC.1) (fun x => uu (s.getD x 0)) e q cq (REPS.getD r [])
        (44 + (REPS.getD r []).length - E) :=
    fun H => HypJ.relabelU H (fun x => s.getD x 0) hσ hσi _ hFr (REPS_Fdeg r hr) _ (by rw [hlr])
  by_cases hlow : E ≤ 12
  · exact closeLow r E hr hlow (RU H0)
  have hEc0 : 13 ≤ (C.filter fun e => ∀ v ∈ e, v ∉ U).card := by rw [← hEdef]; omega
  have hc := avoid_le_choose C U hloop
  rw [← hEdef] at hc
  have ue_of : ∀ (e : Nat → V) (q : Nat), (∀ a < q, e a ∈ Wset C U) → ∀ x < 4, ∀ a < q, uu x ≠ e a :=
    fun e q eW x hx a ha h => wset_notU C U (eW a ha) (h ▸ huU x hx)
  rcases comp_shape G C hC.1 U hT (by convert hEc0 using 3) with hW | ⟨A, B, hA, hB, hAU, hBU, hAB, hAc, hBc, hABn, h13⟩
  · have hW6 : 6 ≤ (Wset C U).card := by
      by_contra h
      have := Nat.choose_le_choose 2 (show (Wset C U).card ≤ 5 by omega)
      have h52 : Nat.choose 5 2 = 10 := by decide
      omega
    by_cases hhi : 18 ≤ E
    · have hW7 : (Wset C U).card = 7 := by
        by_contra h
        have := Nat.choose_le_choose 2 (show (Wset C U).card ≤ 6 by omega)
        have h62 : Nat.choose 6 2 = 15 := by decide
        omega
      exact absurd (k7c_cell G hC8 C hC hdeg U hW7 hhi) (by omega)
    rcases (by omega : (Wset C U).card = 6 ∨ (Wset C U).card = 7) with h6 | h7
    · obtain ⟨e, einj, eW, We⟩ := label (Wset C U) 6 h6 (by decide)
      have H6 := HypJ.setQ H0 e 6 (cq6Of (qm6Of (edgeInducedGraph G C hC.1) e)) einj (ue_of e 6 eW)
        (fun a ha b hb => cQ_qm6Of a b ha hb) (cq6Of_lt _)
      have hcnt := count_gen C U e 6 15 pr6 pr6_lt pr6_inj pr6_cover hloop einj
        (fun v w h hv hw => We v (wset_cover C U v w h hv hw)) (fun a ha => wset_notU C U (eW a ha))
        (qm6Of (edgeInducedGraph G C hC.1) e) (fun p => mem_qm6Of p)
      have h15 : popc 15 (qm6Of (edgeInducedGraph G C hC.1) e) ≤ 15 := by
        rw [popc_cntR]; exact cntR_le _ 15
      exact C6 _ e _ r E hr (by omega) (by omega) (RU H6) hcnt.symm
    · obtain ⟨e, einj, eW, We⟩ := label (Wset C U) 7 h7 (by decide)
      have H7 := HypJ.setQ H0 e 7 (cqOf (qmOf (edgeInducedGraph G C hC.1) e)) einj (ue_of e 7 eW)
        (fun a ha b hb => cQ_qmOf a b ha hb) (cqOf_lt _)
      have hcnt := count_gen C U e 7 21 pr prs_lt pr_inj prs_cover hloop einj
        (fun v w h hv hw => We v (wset_cover C U v w h hv hw)) (fun a ha => wset_notU C U (eW a ha))
        (qmOf (edgeInducedGraph G C hC.1) e) (fun p => mem_qmOf p)
      exact C7 _ e _ r E hr (by omega) (by omega) (RU H7) hcnt.symm
        (hiso_of G C hC.1 U e 7 eW We)
  · have hE13 : E = 13 := by rw [hEdef]; convert h13 using 3
    obtain ⟨eA, eAinj, eAm, Ame⟩ := label A 5 hA (by decide)
    obtain ⟨eB, eBinj, eBm, Bme⟩ := label B 3 hB (by decide)
    let e : Nat → V := fun a => if a < 5 then eA a else eB (a - 5)
    have einj : ∀ a < 8, ∀ b < 8, e a = e b → a = b := by
      intro a ha b hb h
      simp only [e] at h
      by_cases h1 : a < 5 <;> by_cases h2 : b < 5 <;> simp only [h1, h2, if_true, if_false] at h
      · exact eAinj a h1 b h2 h
      · exact absurd h (hAB _ (eAm a h1) _ (eBm (b - 5) (by omega)))
      · exact absurd h.symm (hAB _ (eAm b h2) _ (eBm (a - 5) (by omega)))
      · have := eBinj (a - 5) (by omega) (b - 5) (by omega) h; omega
    have eU : ∀ a < 8, e a ∉ U := by
      intro a ha
      simp only [e]
      split
      · exact hAU _ (eAm a (by assumption))
      · exact hBU _ (eBm (a - 5) (by omega))
    have cQ : ∀ a < 8, ∀ b < 8, ((edgeInducedGraph G C hC.1).Adj (e a) (e b) ↔ adjQ K53 a b = true) := by
      intro a ha b hb
      rw [K53_adj a ha b hb]
      show s(e a, e b) ∈ C ↔ _
      by_cases hab : a = b
      · subst hab; simp [hloop]
      · simp only [e]
        by_cases h1 : a < 5 <;> by_cases h2 : b < 5
        · have hr : (a != b && ((decide (a < 5) && decide (b < 5)) || (decide (5 ≤ a) && decide (5 ≤ b)))) = true := by
            simp [hab, h1, h2]
          rw [hr, if_pos h1, if_pos h2]
          exact iff_of_true (hAc _ (eAm a h1) _ (eAm b h2) (fun h => hab (eAinj a h1 b h2 h))) rfl
        · have hr : (a != b && ((decide (a < 5) && decide (b < 5)) || (decide (5 ≤ a) && decide (5 ≤ b)))) = false := by
            simp [h2, show ¬ 5 ≤ a by omega]
          rw [hr, if_pos h1, if_neg h2]
          exact iff_of_false (hABn _ (eAm a h1) _ (eBm (b - 5) (by omega))) (by simp)
        · have hr : (a != b && ((decide (a < 5) && decide (b < 5)) || (decide (5 ≤ a) && decide (5 ≤ b)))) = false := by
            simp [h1, show ¬ 5 ≤ b by omega]
          rw [hr, if_neg h1, if_pos h2]
          refine iff_of_false (fun h => ?_) (by simp)
          rw [Sym2.eq_swap] at h
          exact hABn _ (eAm b h2) _ (eBm (a - 5) (by omega)) h
        · have hr : (a != b && ((decide (a < 5) && decide (b < 5)) || (decide (5 ≤ a) && decide (5 ≤ b)))) = true := by
            simp [hab, show 5 ≤ a by omega, show 5 ≤ b by omega]
          rw [hr, if_neg h1, if_neg h2]
          exact iff_of_true (hBc _ (eBm (a - 5) (by omega)) _ (eBm (b - 5) (by omega))
            (fun h => hab (by have := eBinj (a - 5) (by omega) (b - 5) (by omega) h; omega))) rfl
    have H8 := HypJ.setQ H0 e 8 K53 einj (fun x hx a ha h => eU a ha (h ▸ huU x hx)) cQ K53_lt
    have H8' := RU H8
    rw [hE13] at H8'
    exact C8 _ e r hr H8'

end K4D10G.Cell43
end
