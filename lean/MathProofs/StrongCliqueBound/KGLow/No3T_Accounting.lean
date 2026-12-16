import MathProofs.StrongCliqueBound.KGLow.No3T_Compl
import MathProofs.StrongCliqueBound.KGLow.Staircase_Arith

/-!
  #7 `KGLow.No3T_Accounting`: Public `delGraph` accounting bridge (`E6`) and Lemma 5.2
  (`NO-3T` master inequality and subset-complement lower bound, `PROOF_R1.md` §5.2).
-/

namespace KGLow

open SimpleGraph

section

section ClassicalBridge

open scoped Classical

private lemma card_filter_mem_edgeFinset_le_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (E : Finset (Sym2 V))
    (hE : E ⊆ G.edgeFinset) (x : V) :
    (E.filter (fun e => x ∈ e)).card ≤ G.degree x := by
  have hsub : E.filter (fun e => x ∈ e) ⊆ (G.neighborFinset x).image (fun y => s(x, y)) := by
    intro e he
    obtain ⟨heE, hxe⟩ := Finset.mem_filter.mp he
    have heG : e ∈ G.edgeSet := (G.mem_edgeFinset).mp (hE heE)
    rcases e with ⟨a, b⟩
    have hadj : G.Adj a b := heG
    rcases Sym2.mem_iff.mp hxe with rfl | rfl
    · exact Finset.mem_image.mpr ⟨b, (G.mem_neighborFinset x b).mpr hadj, rfl⟩
    · refine Finset.mem_image.mpr ⟨a, (G.mem_neighborFinset x a).mpr hadj.symm, ?_⟩
      exact Sym2.eq_swap
  exact le_trans (Finset.card_le_card hsub) (Finset.card_image_le.trans (by simp))

private lemma card_filter_U_add_inducedEdges_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet)
    (U : Finset V) (Δ : ℕ) (hΔ : ∀ x ∈ U, G.degree x ≤ Δ) :
    (C.filter (fun e => ∃ v ∈ e, v ∈ U)).card + (KGen.inducedEdges G U).card ≤ U.card * Δ := by
  let E_G := G.edgeFinset.filter (fun e => ∃ v ∈ e, v ∈ U)
  let E_in := KGen.inducedEdges G U
  let E_cross := E_G.filter (fun e => ¬ ∀ v ∈ e, v ∈ U)
  have hsubC : C.filter (fun e => ∃ v ∈ e, v ∈ U) ⊆ E_G := by
    intro e he
    obtain ⟨heC, hv⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr (hC e heC), hv⟩
  have hE_in_eq : E_in = E_G.filter (fun e => ∀ v ∈ e, v ∈ U) := by
    ext e
    simp only [E_in, KGen.inducedEdges, E_G, Finset.mem_filter]
    constructor
    · rintro ⟨he, hall⟩
      obtain ⟨a, b⟩ := e
      exact ⟨⟨he, ⟨a, Sym2.mem_mk_left a b, hall a (Sym2.mem_mk_left a b)⟩⟩, hall⟩
    · rintro ⟨⟨he, _⟩, hall⟩
      exact ⟨he, hall⟩
  have hpart : E_in.card + E_cross.card = E_G.card := by
    rw [hE_in_eq]
    exact Finset.card_filter_add_card_filter_not (s := E_G) (p := fun e => ∀ v ∈ e, v ∈ U)
  have hsum_in : 2 * E_in.card ≤ ∑ e ∈ E_in, (U.filter (fun x => x ∈ e)).card := by
    calc 2 * E_in.card = ∑ _e ∈ E_in, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ e ∈ E_in, (U.filter (fun x => x ∈ e)).card := by
        refine Finset.sum_le_sum fun e he => ?_
        obtain ⟨heG, hall⟩ := Finset.mem_filter.mp he
        rcases e with ⟨a, b⟩
        have hadj : G.Adj a b := (G.mem_edgeFinset).mp heG
        have hne : a ≠ b := G.ne_of_adj hadj
        have haU : a ∈ U := hall a (Sym2.mem_mk_left a b)
        have hbU : b ∈ U := hall b (Sym2.mem_mk_right a b)
        have hsub2 : ({a, b} : Finset V) ⊆ U.filter (fun x => x ∈ s(a, b)) := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨haU, Sym2.mem_mk_left _ _⟩
          · exact Finset.mem_filter.mpr ⟨hbU, Sym2.mem_mk_right _ _⟩
        exact (Finset.card_pair hne) ▸ Finset.card_le_card hsub2
  have hsum_cross : E_cross.card ≤ ∑ e ∈ E_cross, (U.filter (fun x => x ∈ e)).card := by
    calc E_cross.card = ∑ _e ∈ E_cross, 1 := by simp
      _ ≤ ∑ e ∈ E_cross, (U.filter (fun x => x ∈ e)).card := by
        refine Finset.sum_le_sum fun e he => ?_
        obtain ⟨heEG, _⟩ := Finset.mem_filter.mp he
        obtain ⟨_, v, hve, hvU⟩ := Finset.mem_filter.mp heEG
        exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvU, hve⟩⟩
  have hsum_G : ∑ e ∈ E_in, (U.filter (fun x => x ∈ e)).card +
      ∑ e ∈ E_cross, (U.filter (fun x => x ∈ e)).card =
      ∑ e ∈ E_G, (U.filter (fun x => x ∈ e)).card := by
    rw [hE_in_eq]
    exact Finset.sum_filter_add_sum_filter_not (s := E_G) (p := fun e => ∀ v ∈ e, v ∈ U)
      (f := fun e => (U.filter (fun x => x ∈ e)).card)
  have hdeg : ∑ e ∈ E_G, (U.filter (fun x => x ∈ e)).card ≤ U.card * Δ := by
    rw [sum_card_filter_mem]
    calc ∑ x ∈ U, (E_G.filter (fun e => x ∈ e)).card
        ≤ ∑ x ∈ U, G.degree x :=
          Finset.sum_le_sum fun x _ =>
            card_filter_mem_edgeFinset_le_degree G E_G (Finset.filter_subset _ _) x
      _ ≤ ∑ _x ∈ U, Δ := Finset.sum_le_sum fun x hx => hΔ x hx
      _ = U.card * Δ := by simp
  have hleC := Finset.card_le_card hsubC
  change (C.filter (fun e => ∃ v ∈ e, v ∈ U)).card + E_in.card ≤ U.card * Δ
  omega

/-- Public `E6` double-counting + exterior `delGraph` bound for any exterior edge bound. -/
theorem card_edgeFinset_add_inducedEdges_le_delGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet)
    (U : Finset V) (Δ : ℕ) (hΔ : ∀ x ∈ U, G.degree x ≤ Δ) :
    C.card + (KGen.inducedEdges G U).card ≤
      U.card * Δ + (KGen.delGraph (KGen.edgeInducedGraph G C hC) U).edgeFinset.card := by
  let H := KGen.edgeInducedGraph G C hC
  have hpart : (C.filter (fun e => ∃ v ∈ e, v ∈ U)).card +
      (C.filter (fun e => ∀ v ∈ e, v ∉ U)).card = C.card := by
    have hneg : C.filter (fun e => ¬ ∃ v ∈ e, v ∈ U) =
        C.filter (fun e => ∀ v ∈ e, v ∉ U) := by ext e; simp
    rw [← hneg]
    exact Finset.card_filter_add_card_filter_not (s := C) (p := fun e => ∃ v ∈ e, v ∈ U)
  have h1 := card_filter_U_add_inducedEdges_le G C hC U Δ hΔ
  have hsub : C.filter (fun e => ∀ v ∈ e, v ∉ U) ⊆
      (KGen.delGraph H U).edgeFinset.image (Sym2.map Subtype.val) := by
    intro e he
    obtain ⟨heC, hall⟩ := Finset.mem_filter.mp he
    rcases e with ⟨a, b⟩
    have haU : a ∉ U := hall a (Sym2.mem_mk_left a b)
    have hbU : b ∉ U := hall b (Sym2.mem_mk_right a b)
    have heH : s(a, b) ∈ H.edgeFinset := by rw [KGen.edgeInducedGraph_edgeFinset]; exact heC
    have hadj : H.Adj a b := (H.mem_edgeFinset).mp heH
    have ha_del : a ∈ ((⊤ : H.Subgraph).deleteVerts (U : Set V)).verts := by
      simp [SimpleGraph.Subgraph.deleteVerts, haU]
    have hb_del : b ∈ ((⊤ : H.Subgraph).deleteVerts (U : Set V)).verts := by
      simp [SimpleGraph.Subgraph.deleteVerts, hbU]
    refine Finset.mem_image.mpr ⟨s(⟨a, ha_del⟩, ⟨b, hb_del⟩), ?_, rfl⟩
    rw [SimpleGraph.mem_edgeFinset]
    simpa [KGen.delGraph, SimpleGraph.Subgraph.deleteVerts] using ⟨haU, hbU, hadj⟩
  have h2 : (C.filter (fun e => ∀ v ∈ e, v ∉ U)).card ≤
      (KGen.delGraph (KGen.edgeInducedGraph G C hC) U).edgeFinset.card :=
    le_trans (Finset.card_le_card hsub) Finset.card_image_le
  omega

end ClassicalBridge

private lemma card_cross_eq_sum_extNbrs {V : Type*} [Fintype V] [DecidableEq V]
    (C : Finset (Sym2 V)) (U : Finset V) :
    (C.filter (fun e => (∃ v ∈ e, v ∈ U) ∧ ∃ v ∈ e, v ∉ U)).card =
      ∑ x ∈ U, (KGen.extNbrs C U x).card := by
  let E_cross := C.filter (fun e => (∃ v ∈ e, v ∈ U) ∧ ∃ v ∈ e, v ∉ U)
  have h1 : E_cross.card = ∑ e ∈ E_cross, (U.filter (fun x => x ∈ e)).card := by
    calc E_cross.card = ∑ _e ∈ E_cross, 1 := by simp
      _ = ∑ e ∈ E_cross, (U.filter (fun x => x ∈ e)).card := by
        refine Finset.sum_congr rfl fun e he => ?_
        obtain ⟨_, ⟨u, hu, huU⟩, ⟨w, hw, hwU⟩⟩ := Finset.mem_filter.mp he
        rcases e with ⟨a, b⟩
        have huniq : U.filter (fun x => x ∈ s(a, b)) = {u} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hxU, hx⟩
            rcases Sym2.mem_iff.mp hx with rfl | rfl <;>
              rcases Sym2.mem_iff.mp hu with rfl | rfl <;>
              rcases Sym2.mem_iff.mp hw with rfl | rfl <;>
              solve | rfl | exact absurd hxU hwU | exact absurd huU hwU
          · rintro rfl; exact ⟨huU, hu⟩
        rw [huniq, Finset.card_singleton]
  rw [h1, sum_card_filter_mem]
  refine Finset.sum_congr rfl fun x hxU => ?_
  symm
  refine Finset.card_bij (fun w _ => s(x, w)) ?_ ?_ ?_
  · intro w hw
    simp only [KGen.extNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨hw.2, ⟨x, Sym2.mem_mk_left x w, hxU⟩, ⟨w, Sym2.mem_mk_right x w, hw.1⟩⟩,
       Sym2.mem_mk_left x w⟩
  · intro w₁ _ w₂ hw₂ heq
    have hw₂U : w₂ ∉ U := (Finset.mem_filter.mp hw₂).2.1
    rcases Sym2.eq_iff.mp heq with ⟨_, hw⟩ | ⟨hxw₂, _⟩
    · exact hw
    · exact absurd (hxw₂ ▸ hxU) hw₂U
  · intro e he
    obtain ⟨heCr, hxe⟩ := Finset.mem_filter.mp he
    obtain ⟨heC, _, ⟨w, hw, hwU⟩⟩ := Finset.mem_filter.mp heCr
    rcases e with ⟨a, b⟩
    rcases Sym2.mem_iff.mp hxe with rfl | rfl <;> rcases Sym2.mem_iff.mp hw with rfl | rfl
    · exact absurd hxU hwU
    · exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwU, heC⟩, rfl⟩
    · exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwU, Sym2.eq_swap ▸ heC⟩, Sym2.eq_swap⟩
    · exact absurd hxU hwU

/-- **Lemma 5.2(2) (`NO-3T` Master Inequality):** lower bound on `2(|E(F)| - ∑_{x ∈ U} e_x)`. -/
theorem no3T_master_ineq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k Δ : ℕ} (hk : 3 ≤ k) (hkΔ : k ≤ Δ)
    (C : Finset (Sym2 V)) (hC : CCKP43.IsStrongCliqueSet G C)
    (U : Finset V) (hdeg : ∀ x ∈ U, G.degree x ≤ Δ)
    {d : ℕ} (hdk : d ≤ k - 1) (hU : U.card = 2 * k - 1 - d)
    (hT : KGen.compHalfSum (KGen.edgeInducedGraph G C hC.1) U ≤ d)
    (δ : ℕ) (hC_low : (2 * k - 1) * (Δ - k + 1) + 1 ≤ C.card + δ) :
    baseZ (k : ℤ) (Δ : ℤ) (δ : ℤ) (d : ℤ) ≤
      2 * ((complEdges G U).card : ℤ) - 2 * ∑ x ∈ U, (slackE G C U Δ x : ℤ) := by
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
  have hCin_le : C_in.card ≤ (KGen.inducedEdges G U).card := Finset.card_le_card fun e he => by
    obtain ⟨heC, hall⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr (hC.1 e heC), hall⟩
  have hCcr_eq : C_cross.card = ∑ x ∈ U, (KGen.extNbrs C U x).card := card_cross_eq_sum_extNbrs C U
  have hCout_le : C_out.card ≤ d * (2 * d + 1) := by
    have h0 := KGen.card_filter_avoid_U_le G C hC.1 U
    have h1 : KGen.compHalfSum (KGen.edgeInducedGraph G C hC.1) U *
        (2 * KGen.compHalfSum (KGen.edgeInducedGraph G C hC.1) U + 1) ≤ d * (2 * d + 1) :=
      Nat.mul_le_mul hT (by omega)
    exact le_trans h0 h1
  have hsum_deg : ∑ x ∈ U, ((KGen.extNbrs C U x).card + degInU G U x + slackE G C U Δ x) = U.card * Δ := by
    calc ∑ x ∈ U, ((KGen.extNbrs C U x).card + degInU G U x + slackE G C U Δ x)
        = ∑ x ∈ U, ((KGen.extNbrs C U x).card + scoreF G C U Δ x) := by
          refine Finset.sum_congr rfl fun x _ => by unfold scoreF; omega
      _ = ∑ _x ∈ U, Δ := Finset.sum_congr rfl fun x hx =>
          card_extNbrs_add_scoreF_eq G C hC.1 U Δ (hdeg x hx)
      _ = U.card * Δ := by simp
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← two_mul_inducedEdges_eq_sum_degInU,
    ← hCcr_eq] at hsum_deg
  have hIU := two_mul_inducedEdges_add_complEdges G U
  have hnat : 2 * C.card + U.card * (U.card - 1) + 2 * ∑ x ∈ U, slackE G C U Δ x ≤
      2 * (U.card * Δ) + 2 * (complEdges G U).card + 2 * (d * (2 * d + 1)) := by
    omega
  have hnatZ : (2 : ℤ) * C.card + (U.card : ℤ) * ((U.card - 1 : ℕ) : ℤ) +
      2 * ∑ x ∈ U, (slackE G C U Δ x : ℤ) ≤
      2 * ((U.card : ℤ) * (Δ : ℤ)) + 2 * ((complEdges G U).card : ℤ) + 2 * ((d : ℤ) * (2 * d + 1)) := by
    have h1 := Int.ofNat_le.mpr hnat
    simp only [Int.natCast_add, Int.natCast_mul, Nat.cast_sum, Nat.cast_one, Nat.cast_ofNat] at h1
    omega
  have hClowZ : (2 * (k : ℤ) - 1) * ((Δ : ℤ) - k + 1) + 1 ≤ (C.card : ℤ) + (δ : ℤ) := by
    have h1 := Int.ofNat_le.mpr hC_low
    simp only [Int.natCast_add, Int.natCast_mul, Nat.cast_one] at h1
    have hsub : ((Δ - k : ℕ) : ℤ) + 1 = (Δ : ℤ) - (k : ℤ) + 1 := by omega
    have hksub : ((2 * k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 1 := by omega
    rw [hsub, hksub] at h1
    exact h1
  have hUZ : (U.card : ℤ) = 2 * (k : ℤ) - 1 - (d : ℤ) := by omega
  have hU1Z : ((U.card - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 2 - (d : ℤ) := by omega
  rw [hUZ, hU1Z] at hnatZ
  have hid : baseZ (k : ℤ) (Δ : ℤ) (δ : ℤ) (d : ℤ) =
      2 * ((2 * (k : ℤ) - 1) * ((Δ : ℤ) - k + 1) + 1 - (δ : ℤ)) +
      (2 * (k : ℤ) - 1 - d) * (2 * (k : ℤ) - 2 - d) -
      2 * ((2 * (k : ℤ) - 1 - d) * (Δ : ℤ)) - 2 * ((d : ℤ) * (2 * d + 1)) := by
    unfold baseZ; grind
  omega

/-- **Lemma 5.2(3) (Subset-Complement Bound):** for any partition `S ⊔ B = U` and lower bound
`M ≤ f(x)` on `B`, bounds `2|E(F[S])|` below by `2 β^* |B| + baseZ + ...`. -/
theorem no3T_subset_compl_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k Δ : ℕ} (hk : 3 ≤ k) (hkΔ : k ≤ Δ)
    (C : Finset (Sym2 V)) (hC : CCKP43.IsStrongCliqueSet G C)
    (U : Finset V) (hdeg : ∀ x ∈ U, G.degree x ≤ Δ)
    {d : ℕ} (hdk : d ≤ k - 1) (hU : U.card = 2 * k - 1 - d)
    (hT : KGen.compHalfSum (KGen.edgeInducedGraph G C hC.1) U ≤ d)
    (δ : ℕ) (hC_low : (2 * k - 1) * (Δ - k + 1) + 1 ≤ C.card + δ)
    (S B : Finset V) (hdisj : Disjoint S B) (hun : S ∪ B = U)
    (M : ℤ) (hM : ∀ x ∈ B, M ≤ (scoreF G C U Δ x : ℤ)) :
    2 * (M - ((U.card : ℤ) - 1)) * (B.card : ℤ) + baseZ (k : ℤ) (Δ : ℤ) (δ : ℤ) (d : ℤ) +
        2 * ((complEdges G B).card : ℤ) + 2 * ∑ x ∈ S, (slackE G C U Δ x : ℤ) ≤
      2 * ((complEdges G S).card : ℤ) := by
  have hB_sub : B ⊆ U := hun ▸ Finset.subset_union_right
  have hm := no3T_master_ineq G hk hkΔ C hC U hdeg hdk hU hT δ hC_low
  have hsplit : 2 * ((complEdges G U).card : ℤ) + 2 * ((complEdges G B).card : ℤ) =
      2 * ((complEdges G S).card : ℤ) + 2 * ∑ x ∈ B, (complDeg G U x : ℤ) := by
    have h0 : ((2 * (complEdges G U).card + 2 * (complEdges G B).card : ℕ) : ℤ) =
        ((2 * (complEdges G S).card + 2 * ∑ x ∈ B, complDeg G U x : ℕ) : ℤ) :=
      congrArg Nat.cast (two_mul_complEdges_split G hdisj hun)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat] at h0
    exact h0
  have hsum_e : ∑ x ∈ U, (slackE G C U Δ x : ℤ) =
      ∑ x ∈ S, (slackE G C U Δ x : ℤ) + ∑ x ∈ B, (slackE G C U Δ x : ℤ) := by
    rw [← hun, Finset.sum_union hdisj]
  have hB_const : ∑ _x ∈ B, (M - ((U.card : ℤ) - 1)) = (B.card : ℤ) * (M - ((U.card : ℤ) - 1)) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have hB_sum : (B.card : ℤ) * (M - ((U.card : ℤ) - 1)) ≤
      ∑ x ∈ B, ((slackE G C U Δ x : ℤ) - (complDeg G U x : ℤ)) := by
    calc (B.card : ℤ) * (M - ((U.card : ℤ) - 1))
        = ∑ _x ∈ B, (M - ((U.card : ℤ) - 1)) := hB_const.symm
      _ ≤ ∑ x ∈ B, ((slackE G C U Δ x : ℤ) - (complDeg G U x : ℤ)) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hsc : (degInU G U x : ℤ) + (complDeg G U x : ℤ) = (U.card : ℤ) - 1 := by
            have h0 : ((degInU G U x + complDeg G U x : ℕ) : ℤ) = ((U.card - 1 : ℕ) : ℤ) :=
              congrArg Nat.cast (degInU_add_complDeg_eq G U (hB_sub hx))
            rw [Nat.cast_add] at h0
            have hU1 : 1 ≤ U.card := by omega
            omega
          have hMx := hM x hx
          have hfx : (scoreF G C U Δ x : ℤ) = (degInU G U x : ℤ) + (slackE G C U Δ x : ℤ) := by
            unfold scoreF
            rw [Nat.cast_add]
          omega
  rw [Finset.sum_sub_distrib] at hB_sum
  have hmul_comm : (M - ((U.card : ℤ) - 1)) * (B.card : ℤ) =
      (B.card : ℤ) * (M - ((U.card : ℤ) - 1)) := Int.mul_comm _ _
  rw [Int.mul_assoc 2 (M - ((U.card : ℤ) - 1)) (B.card : ℤ)]
  omega

end
end KGLow
