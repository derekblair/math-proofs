module

public import K4D12.W2Special
public import K4D11.Wall1_D11

/-!
  `K4D11.Acct`: the raw per-vertex accounting `|C| ≤ C_in + Σ_{x∈U} n_x + |C avoiding U|` and the
  `F`-degree facts used by the cells `(5, T ≤ 2)` and sparse `(4,3)`; **Lemma W5** (`PROOF_K4D11.md`
  §8): `|U| = 5`, `≤ 7` edges of `C` avoid `U` and `|C| ≥ 57` force a `C₈` (all `n_x ≥ 6`,
  `|F| ≥ 5`, staircase route on `U`). Native, Neon review pending.
-/

namespace K4D11

open SimpleGraph KGen KGLow K4D12

-- keep lint logs (which embed the absolute source path) out of the .olean, so cold replay is byte-identical
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

@[expose] public section

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem acct_raw (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset (Sym2 V))
    (hC : ∀ e ∈ C, e ∈ G.edgeSet) (U : Finset V) :
    C.card ≤ (inducedEdges G U).card + ∑ x ∈ U, (extNbrs C U x).card +
      (C.filter fun e => ∀ v ∈ e, v ∉ U).card := by
  let C_in := C.filter (fun e => ∀ v ∈ e, v ∈ U)
  let C_cross := C.filter (fun e => (∃ v ∈ e, v ∈ U) ∧ ∃ v ∈ e, v ∉ U)
  let C_out := C.filter (fun e => ∀ v ∈ e, v ∉ U)
  have hpart1 : (C.filter (fun e => ∃ v ∈ e, v ∈ U)).card + C_out.card = C.card := by
    have hneg : C.filter (fun e => ¬ ∃ v ∈ e, v ∈ U) = C_out := by ext e; simp [C_out]
    rw [← hneg]
    exact Finset.card_filter_add_card_filter_not (s := C) (p := fun e => ∃ v ∈ e, v ∈ U)
  have hpart2 : C_in.card + C_cross.card = (C.filter (fun e => ∃ v ∈ e, v ∈ U)).card := by
    have hCin : C_in = (C.filter (fun e => ∃ v ∈ e, v ∈ U)).filter (fun e => ∀ v ∈ e, v ∈ U) := by
      ext e
      simp only [C_in, Finset.mem_filter]
      constructor
      · intro ⟨heC, hall⟩
        obtain ⟨a, b⟩ := e
        exact ⟨⟨heC, ⟨a, Sym2.mem_mk_left a b, hall a (Sym2.mem_mk_left a b)⟩⟩, hall⟩
      · rintro ⟨⟨heC, _⟩, hall⟩; exact ⟨heC, hall⟩
    have hCcr : C_cross = (C.filter (fun e => ∃ v ∈ e, v ∈ U)).filter (fun e => ¬ ∀ v ∈ e, v ∈ U) := by
      ext e
      simp only [C_cross, Finset.mem_filter]
      constructor
      · rintro ⟨heC, hex, ⟨v, hve, hvU⟩⟩
        exact ⟨⟨heC, hex⟩, fun hall => hvU (hall v hve)⟩
      · rintro ⟨⟨heC, hex⟩, hnot⟩
        refine ⟨heC, hex, ?_⟩
        by_contra hnone
        exact hnot fun v hv => by_contra fun hvU => hnone ⟨v, hv, hvU⟩
    rw [hCin, hCcr]
    exact Finset.card_filter_add_card_filter_not (s := C.filter (fun e => ∃ v ∈ e, v ∈ U))
      (p := fun e => ∀ v ∈ e, v ∈ U)
  have hCin_le : C_in.card ≤ (inducedEdges G U).card := Finset.card_le_card fun e he => by
    obtain ⟨heC, hall⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr (hC e heC), hall⟩
  have hCcr_eq : C_cross.card = ∑ x ∈ U, (extNbrs C U x).card :=
    K4D13.card_cross_eq_sum_extNbrs C U
  change C.card ≤ (inducedEdges G U).card + ∑ x ∈ U, (extNbrs C U x).card + C_out.card
  omega

/-- `F`-edges avoiding `x` live on `U - x`: `|F| ≤ d_F(x) + |F[U - x]|`. -/
theorem complEdges_le_complDeg_add (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    {x : V} (hx : x ∈ U) :
    (complEdges G U).card ≤ complDeg G U x + (complEdges G (U.erase x)).card := by
  have hp := Finset.card_filter_add_card_filter_not (s := complEdges G U) (p := fun e => x ∈ e)
  rw [card_filter_complEdges_eq G U hx] at hp
  have hsub : (complEdges G U).filter (fun e => ¬ x ∈ e) ⊆ complEdges G (U.erase x) := by
    intro e he
    obtain ⟨heF, hxe⟩ := Finset.mem_filter.mp he
    obtain ⟨hc, hni⟩ := Finset.mem_sdiff.mp heF
    obtain ⟨hnd, hall⟩ := mem_completeEdges.mp hc
    refine Finset.mem_sdiff.mpr ⟨mem_completeEdges.mpr ⟨hnd, fun v hv =>
      Finset.mem_erase.mpr ⟨fun h => hxe (h ▸ hv), hall v hv⟩⟩, fun hin => hni ?_⟩
    obtain ⟨heG, -⟩ := Finset.mem_filter.mp hin
    exact Finset.mem_filter.mpr ⟨heG, hall⟩
  have := Finset.card_le_card hsub
  omega

/-- Per-vertex form: `n_x + deg_U(x) + s_x = Δ` and `deg_U(x) + d_F(x) = |U| - 1`. -/
theorem n_eq (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset (Sym2 V))
    (hC : ∀ e ∈ C, e ∈ G.edgeSet) (U : Finset V) {Δ : ℕ} {x : V} (hx : x ∈ U)
    (hd : G.degree x ≤ Δ) :
    (extNbrs C U x).card + (U.card - 1 - complDeg G U x) + slackE G C U Δ x = Δ ∧
      complDeg G U x ≤ U.card - 1 := by
  have h1 := card_extNbrs_add_scoreF_eq G C hC U Δ hd
  have h2 := degInU_add_complDeg_eq G U hx
  unfold scoreF at h1
  omega

lemma sum_le_special {U : Finset V} (f g : V → ℕ) (hfg : ∀ x ∈ U, f x ≤ g x) {l : V}
    (hl : l ∈ U) : ∑ x ∈ U, f x + g l ≤ ∑ x ∈ U, g x + f l := by
  rw [← Finset.add_sum_erase U f hl, ← Finset.add_sum_erase U g hl]
  have := Finset.sum_le_sum (s := U.erase l) fun x hx => hfg x (Finset.mem_of_mem_erase hx)
  omega

lemma sum_le_special2 {U : Finset V} (f g : V → ℕ) (hfg : ∀ x ∈ U, f x ≤ g x) {l1 l2 : V}
    (h1 : l1 ∈ U) (h2 : l2 ∈ U) (h12 : l1 ≠ l2) :
    ∑ x ∈ U, f x + g l1 + g l2 ≤ ∑ x ∈ U, g x + f l1 + f l2 := by
  rw [← Finset.add_sum_erase U f h1, ← Finset.add_sum_erase U g h1]
  have := sum_le_special (U := U.erase l1) f g (fun x hx => hfg x (Finset.mem_of_mem_erase hx))
    (Finset.mem_erase.mpr ⟨Ne.symm h12, h2⟩)
  omega

/-- **Lemma W5.** -/
theorem w5_refute (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C)
    (U : Finset V) (hdeg : ∀ x ∈ U, G.degree x ≤ 11) (hU : U.card = 5)
    (hout : (C.filter fun e => ∀ v ∈ e, v ∉ U).card ≤ 7) (hC_low : 57 ≤ C.card) : False := by
  have hac := acct_raw G C hC.1 U
  have hsumI := two_mul_inducedEdges_eq_sum_degInU G U
  have hsumF := two_mul_complEdges_eq_sum_complDeg G U
  have hIF := two_mul_inducedEdges_add_complEdges G U
  rw [hU] at hIF
  -- `Σ n_x + Σ deg_U + Σ s_x = 55`
  have hrow : ∀ x ∈ U, (extNbrs C U x).card + degInU G U x + slackE G C U 11 x = 11 := fun x hx => by
    have := card_extNbrs_add_scoreF_eq G C hC.1 U 11 (hdeg x hx); unfold scoreF at this; omega
  have hsum : ∑ x ∈ U, (extNbrs C U x).card + ∑ x ∈ U, degInU G U x +
      ∑ x ∈ U, slackE G C U 11 x = 55 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_congr rfl hrow]
    simp [hU]
  have hS : (inducedEdges G U).card + ∑ x ∈ U, slackE G C U 11 x ≤ 5 := by omega
  have hF5 : 5 + ∑ x ∈ U, slackE G C U 11 x ≤ (complEdges G U).card := by omega
  have hvalid : ∀ x ∈ U, scoreF G C U 11 x ≤ 5 := by
    intro x hx
    have hsl : slackE G C U 11 x ≤ ∑ y ∈ U, slackE G C U 11 y :=
      Finset.single_le_sum (f := fun y => slackE G C U 11 y) (fun _ _ => Nat.zero_le _) hx
    have hsplit := complEdges_le_complDeg_add G U hx
    have hIF' := two_mul_inducedEdges_add_complEdges G (U.erase x)
    rw [Finset.card_erase_of_mem hx, hU] at hIF'
    have h2 := degInU_add_complDeg_eq G U hx
    rw [hU] at h2
    unfold scoreF
    omega
  let e := U.equivFin
  let u : Fin 5 → V := fun a => (e.symm (Fin.cast hU.symm a)).1
  have hu_mem : ∀ a, u a ∈ U := fun a => (e.symm (Fin.cast hU.symm a)).2
  have hu_inj : Function.Injective u := fun a b h => by
    have := e.symm.injective (Subtype.ext h)
    exact Fin.cast_injective _ this
  have hstair : IsStaircaseValid 4 11 (scoreF G C U 11) u := fun a =>
    le_max_of_le_left (hvalid _ (hu_mem a))
  exact stair_contra G (by decide) hC8 C hC U hdeg (m := 5) (by decide) (by decide)
    U Finset.Subset.rfl hU u hu_mem hu_inj hstair (by omega)

end
end K4D11
