module

public import K4D9P.Cell43.K7
public import K4D9P.Cell43.Comp9
public import K4D9P.Cell43.Glue8
public import K4D9P.Q5
public import K4D9P.Q6
public import K4D9P.L43.CloseLow

/-!
K4D9P.Cell43.MainCore9 — the (4,3) cell at Δ = 9 from the four shape closers (phase B1 link; native, Neon review pending).
`cell43_core9`: C₈-free G, Δ(G) ≤ 9, C a strong clique, |U| = 4, T(U) = compHalfSum(H, U) = 3 give |C| ≤ 42, given the
closers `C7` (7 labels, 10 ≤ e ≤ 17), `C6` (6 labels, 10 ≤ e ≤ 15), `C5` (5 labels, e = 10) and `C8` (5 + 3 labels,
10 ≤ e ≤ 13) as hypotheses; `K4D9P.Cell43.Main9` discharges them.
Case split on E = e(H − U): E ≤ 9 (`closeLow`, empty residuals); E ≥ 10: |W| ≤ 7 (|W| = 5, 6, 7; E ≥ 18 needs |W| = 7 and
is Lemma K7C), else `comp_shape9` gives the 5 + 3 split with W = A ∪ B.
-/

@[expose] public section
namespace K4D9P.Cell43
open SimpleGraph KGen K4D9C K4D10M K4D9P

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem pr_inj9 : ∀ p < 21, ∀ p' < 21, pr p = pr p' → p = p' := by decide

theorem pr6_inj9 : ∀ p < 15, ∀ p' < 15, pr6 p = pr6 p' → p = p' := by decide

theorem pr5_inj9 : ∀ p < 10, ∀ p' < 10, pr5 p = pr5 p' → p = p' := by decide

theorem cell43_core9 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 9) (U : Finset V) (hU : U.card = 4)
    (hT : compHalfSum (edgeInducedGraph G C hC.1) U = 3)
    (C7 : ∀ (uu e : Nat → V) (cq : List (Nat × Nat)) (r E : Nat), r < 11 → 10 ≤ E → E ≤ 17 →
      @HypJ V _ _ G (edgeInducedGraph G C hC.1) _ (Classical.decRel _) uu e 7 cq (REPS.getD r [])
        (37 + (REPS.getD r []).length - E) →
      popc 21 (@qmOf V (edgeInducedGraph G C hC.1) (Classical.decRel _) e) = E →
      (∀ a < 7, ∃ b < 7, (edgeInducedGraph G C hC.1).Adj (e a) (e b)) → False)
    (C6 : ∀ (uu e : Nat → V) (cq : List (Nat × Nat)) (r E : Nat), r < 11 → 10 ≤ E → E ≤ 15 →
      @HypJ V _ _ G (edgeInducedGraph G C hC.1) _ (Classical.decRel _) uu e 6 cq (REPS.getD r [])
        (37 + (REPS.getD r []).length - E) →
      popc 15 (@qm6Of V (edgeInducedGraph G C hC.1) (Classical.decRel _) e) = E →
      (∀ a < 6, ∃ b < 6, (edgeInducedGraph G C hC.1).Adj (e a) (e b)) → False)
    (C5 : ∀ (uu e : Nat → V) (cq : List (Nat × Nat)) (r : Nat), r < 11 →
      @HypJ V _ _ G (edgeInducedGraph G C hC.1) _ (Classical.decRel _) uu e 5 cq (REPS.getD r [])
        (37 + (REPS.getD r []).length - 10) →
      popc 10 (@qm5Of V (edgeInducedGraph G C hC.1) (Classical.decRel _) e) = 10 → False)
    (C8 : ∀ (uu e : Nat → V) (cq : List (Nat × Nat)) (r E : Nat), r < 11 → 10 ≤ E → E ≤ 13 →
      @HypJ V _ _ G (edgeInducedGraph G C hC.1) _ (Classical.decRel _) uu e 8 cq (REPS.getD r [])
        (37 + (REPS.getD r []).length - E) →
      (∀ a < 5, ∀ b < 8, 5 ≤ b → ¬ (edgeInducedGraph G C hC.1).Adj (e a) (e b)) →
      popc 13 (@qm8Of V (edgeInducedGraph G C hC.1) (Classical.decRel _) e) = E →
      (∀ a < 8, ∃ b < 8, (edgeInducedGraph G C hC.1).Adj (e a) (e b)) → False) :
    C.card ≤ 42 := by
  let _ : DecidableRel (edgeInducedGraph G C hC.1).Adj := Classical.decRel _
  by_contra hlt
  push Not at hlt
  have hloop : ∀ v, s(v, v) ∉ C := fun v h => G.loopless.irrefl _ (hC.1 _ h)
  set E := (C.filter fun e => ∀ v ∈ e, v ∉ U).card with hEdef
  obtain ⟨uu, uinj, huU, hUu⟩ := label U 4 hU (by decide)
  have hacct := acct G C hC.1 U uu huU hUu
  have hF6 := Fof6_le (pat G uu)
  have H0 : HypJ G (edgeInducedGraph G C hC.1) uu uu 0 [] (Fof6 (pat G uu)) (37 + (Fof6 (pat G uu)).length - E) :=
    ⟨sc_of G C hC, free_of G hC8, hdeg, fun x hx y hy h => uinj x hx y hy h,
      fun a ha => absurd ha (Nat.not_lt_zero _), fun x _ a ha => absurd ha (Nat.not_lt_zero _),
      gU_of G uu, fun a ha => absurd ha (Nat.not_lt_zero _), fun p hp => absurd hp List.not_mem_nil,
      Fdeg_of G uu, by omega⟩
  obtain ⟨r, hr, s, hs, hlr, hFr⟩ := pattern_rep G uu
  obtain ⟨hσ, hσi⟩ := S4_ok s hs
  have RU : ∀ {e : Nat → V} {q : Nat} {cq : List (Nat × Nat)},
      HypJ G (edgeInducedGraph G C hC.1) uu e q cq (Fof6 (pat G uu)) (37 + (Fof6 (pat G uu)).length - E) →
      HypJ G (edgeInducedGraph G C hC.1) (fun x => uu (s.getD x 0)) e q cq (REPS.getD r [])
        (37 + (REPS.getD r []).length - E) :=
    fun H => HypJ.relabelU H (fun x => s.getD x 0) hσ hσi _ hFr (REPS_Fdeg r hr) _ (by rw [hlr])
  by_cases hlow : E ≤ 9
  · exact K4D9P.L43.CloseLow.closeLow r E hr hlow (RU H0)
  have hEc0 : 10 ≤ (C.filter fun e => ∀ v ∈ e, v ∉ U).card := by rw [← hEdef]; omega
  have hc := avoid_le_choose C U hloop
  rw [← hEdef] at hc
  have ue_of : ∀ (e : Nat → V) (q : Nat), (∀ a < q, e a ∈ Wset C U) → ∀ x < 4, ∀ a < q, uu x ≠ e a :=
    fun e q eW x hx a ha h => wset_notU C U (eW a ha) (h ▸ huU x hx)
  by_cases hW7 : (Wset C U).card ≤ 7
  · have hW5 : 5 ≤ (Wset C U).card := by
      by_contra h
      have := Nat.choose_le_choose 2 (show (Wset C U).card ≤ 4 by omega)
      have h42 : Nat.choose 4 2 = 6 := by decide
      omega
    by_cases hhi : 18 ≤ E
    · have hW7' : (Wset C U).card = 7 := by
        by_contra h
        have := Nat.choose_le_choose 2 (show (Wset C U).card ≤ 6 by omega)
        have h62 : Nat.choose 6 2 = 15 := by decide
        omega
      exact absurd (k7c_cell G hC8 C hC hdeg U hW7' hhi) (by omega)
    rcases (by omega : (Wset C U).card = 5 ∨ (Wset C U).card = 6 ∨ (Wset C U).card = 7) with h5 | h6 | h7
    · obtain ⟨e, einj, eW, We⟩ := label (Wset C U) 5 h5 (by decide)
      have H5 := HypJ.setQ H0 e 5 (cq5Of (qm5Of (edgeInducedGraph G C hC.1) e)) einj (ue_of e 5 eW)
        (fun a ha b hb => cQ_qm5Of a b ha hb) (cq5Of_lt _)
      have hcnt := count_gen C U e 5 10 pr5 pr5_lt pr5_inj9 pr5_cover hloop einj
        (fun v w h hv hw => We v (wset_cover C U v w h hv hw)) (fun a ha => wset_notU C U (eW a ha))
        (qm5Of (edgeInducedGraph G C hC.1) e) (fun p => mem_qm5Of p)
      have h10 : popc 10 (qm5Of (edgeInducedGraph G C hC.1) e) ≤ 10 := by
        rw [popc_cntR]; exact cntR_le _ 10
      have h52 : Nat.choose 5 2 = 10 := by decide
      rw [h5, h52] at hc
      have hE10 : E = 10 := by omega
      have H5' := RU H5
      rw [hE10] at H5'
      exact C5 _ e _ r hr H5' (by omega)
    · obtain ⟨e, einj, eW, We⟩ := label (Wset C U) 6 h6 (by decide)
      have H6 := HypJ.setQ H0 e 6 (cq6Of (qm6Of (edgeInducedGraph G C hC.1) e)) einj (ue_of e 6 eW)
        (fun a ha b hb => cQ_qm6Of a b ha hb) (cq6Of_lt _)
      have hcnt := count_gen C U e 6 15 pr6 pr6_lt pr6_inj9 pr6_cover hloop einj
        (fun v w h hv hw => We v (wset_cover C U v w h hv hw)) (fun a ha => wset_notU C U (eW a ha))
        (qm6Of (edgeInducedGraph G C hC.1) e) (fun p => mem_qm6Of p)
      have h15 : popc 15 (qm6Of (edgeInducedGraph G C hC.1) e) ≤ 15 := by
        rw [popc_cntR]; exact cntR_le _ 15
      exact C6 _ e _ r E hr (by omega) (by omega) (RU H6) hcnt.symm (hiso_of G C hC.1 U e 6 eW We)
    · obtain ⟨e, einj, eW, We⟩ := label (Wset C U) 7 h7 (by decide)
      have H7 := HypJ.setQ H0 e 7 (cqOf (qmOf (edgeInducedGraph G C hC.1) e)) einj (ue_of e 7 eW)
        (fun a ha b hb => cQ_qmOf a b ha hb) (cqOf_lt _)
      have hcnt := count_gen C U e 7 21 pr prs_lt pr_inj9 prs_cover hloop einj
        (fun v w h hv hw => We v (wset_cover C U v w h hv hw)) (fun a ha => wset_notU C U (eW a ha))
        (qmOf (edgeInducedGraph G C hC.1) e) (fun p => mem_qmOf p)
      exact C7 _ e _ r E hr (by omega) (by omega) (RU H7) hcnt.symm (hiso_of G C hC.1 U e 7 eW We)
  · rcases comp_shape9 G C hC.1 U hT (by convert hEc0 using 3) with hW | ⟨A, B, hA, hB, hAU, hBU, hAB, hABn, hsub0⟩
    · exact absurd hW hW7
    have hsub : Wset C U ⊆ A ∪ B := fun v hv => by
      have h := (@Finset.mem_union V (fun a b => Classical.propDecidable (a = b)) A B v).1 (hsub0 hv)
      exact Finset.mem_union.2 h
    have hABc : (A ∪ B).card = 8 := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun a ha hb => hAB a ha a hb rfl), hA, hB]
    have hWAB : Wset C U = A ∪ B := Finset.eq_of_subset_of_card_le hsub (by omega)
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
    have eAB : ∀ a < 8, e a ∈ A ∪ B := by
      intro a ha
      simp only [e]
      split
      · exact Finset.mem_union_left _ (eAm a (by assumption))
      · exact Finset.mem_union_right _ (eBm (a - 5) (by omega))
    have eW : ∀ a < 8, e a ∈ Wset C U := fun a ha => hWAB ▸ eAB a ha
    have We : ∀ v ∈ Wset C U, ∃ a < 8, e a = v := by
      intro v hv
      rw [hWAB] at hv
      rcases Finset.mem_union.1 hv with hv | hv
      · obtain ⟨a, ha, rfl⟩ := Ame v hv
        exact ⟨a, by omega, by simp [e, ha]⟩
      · obtain ⟨b, hb, rfl⟩ := Bme v hv
        exact ⟨b + 5, by omega, by simp [e]⟩
    have hcross : ∀ a < 5, ∀ b < 8, 5 ≤ b → ¬ (edgeInducedGraph G C hC.1).Adj (e a) (e b) := by
      intro a ha b hb h5 hadj
      have h1 : e a = eA a := by simp [e, ha]
      have h2 : e b = eB (b - 5) := by simp [e, show ¬ b < 5 by omega]
      rw [h1, h2] at hadj
      exact hABn _ (eAm a ha) _ (eBm (b - 5) (by omega)) hadj
    have H8 := HypJ.setQ H0 e 8 (cq8Of (qm8Of (edgeInducedGraph G C hC.1) e)) einj (ue_of e 8 eW)
      (fun a ha b hb => cQ_qm8Of hcross a b ha hb) (cq8Of_lt _)
    have hcov : ∀ a < 8, ∀ b < 8, a < b → s(e a, e b) ∈ C → ∃ p < 13, pp8 p = (a, b) := by
      intro a ha b hb hab hC'
      refine pp8_cover a b hb hab ?_
      by_contra hn
      push Not at hn
      exact hcross a hn.2 b hb hn.1 hC'
    have hcnt := count_genC e 8 13 pp8 pp8_lt pp8_inj hcov hloop einj
      (fun v w h hv hw => We v (wset_cover C U v w h hv hw)) (fun a ha => wset_notU C U (eW a ha))
      (qm8Of (edgeInducedGraph G C hC.1) e) (fun p => mem_qm8Of p)
    have h13 : popc 13 (qm8Of (edgeInducedGraph G C hC.1) e) ≤ 13 := by
      rw [popc_cntR]; exact cntR_le _ 13
    exact C8 _ e _ r E hr (by omega) (by omega) (RU H8) hcross hcnt.symm (hiso_of G C hC.1 U e 8 eW We)

end K4D9P.Cell43
end
