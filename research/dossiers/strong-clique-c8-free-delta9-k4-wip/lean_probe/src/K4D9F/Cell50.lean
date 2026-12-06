module

public import K4D10F.Cell51
public import K4D9F.MainC

/-!
K4D9F.Cell50 — cell (5,0) at Δ = 9 (phase B5; native, Neon review pending). The Δ = 10 (5,1) argument verbatim at Δ = 9:
a violation (|C| ≥ 43, T = 0 so no C-edge avoids U, |C| + e(G[U]) ≤ 45) gives n_x ≥ 43 − 4·9 = 7 on U (erase accounting) and
e(G[U]) ≤ 2; some 4-subset S = U − v spans ≤ 1 edge, so S carries a cyclic 4-tuple of non-edges and the sharp lemma
(`K4D10F.c4_cyc`) closes a C8. The Δ-generic counting lemma is a copy of the private one in K4D10F.Cell51.
-/

@[expose] public section
namespace K4D9F
open SimpleGraph KGen K4D10M K4D10F

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem sum_card_filter_mem9 {V : Type*} [DecidableEq V]
    (E : Finset (Sym2 V)) (S : Finset V) :
    ∑ e ∈ E, (S.filter (fun x => x ∈ e)).card =
    ∑ x ∈ S, (E.filter (fun e => x ∈ e)).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

theorem card_filter_mem_edgeFinset_le_degree9 {V : Type*} [Fintype V] [DecidableEq V]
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

theorem card_filter_U_add_inducedEdges_le9 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet)
    (U : Finset V) (Δ : ℕ) (hΔ : ∀ x ∈ U, G.degree x ≤ Δ) :
    (C.filter (fun e => ∃ v ∈ e, v ∈ U)).card + (inducedEdges G U).card ≤ U.card * Δ := by
  let E_G := G.edgeFinset.filter (fun e => ∃ v ∈ e, v ∈ U)
  let E_in := inducedEdges G U
  let E_cross := E_G.filter (fun e => ¬ ∀ v ∈ e, v ∈ U)
  have hsubC : C.filter (fun e => ∃ v ∈ e, v ∈ U) ⊆ E_G := by
    intro e he
    obtain ⟨heC, hv⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr (hC e heC), hv⟩
  have hE_in_eq : E_in = E_G.filter (fun e => ∀ v ∈ e, v ∈ U) := by
    ext e
    simp only [E_in, inducedEdges, E_G, Finset.mem_filter]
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
    rw [sum_card_filter_mem9]
    calc ∑ x ∈ U, (E_G.filter (fun e => x ∈ e)).card
        ≤ ∑ x ∈ U, G.degree x :=
          Finset.sum_le_sum fun x _ =>
            card_filter_mem_edgeFinset_le_degree9 G E_G (Finset.filter_subset _ _) x
      _ ≤ ∑ _x ∈ U, Δ := Finset.sum_le_sum fun x hx => hΔ x hx
      _ = U.card * Δ := by simp
  have hleC := Finset.card_le_card hsubC
  change (C.filter (fun e => ∃ v ∈ e, v ∈ U)).card + E_in.card ≤ U.card * Δ
  omega

/-- erase accounting at Δ = 9: `|C| ≤ |C avoiding U| + 9(|U| − 1) + n_x` -/
theorem nx_lb9 (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet)
    (hdeg : ∀ v, G.degree v ≤ 9) (U : Finset V) (x : V) (hx : x ∈ U) :
    C.card ≤ (C.filter fun e => ∀ v ∈ e, v ∉ U).card + (U.card - 1) * 9 + (extNbrs C U x).card := by
  have h1 := card_filter_U_add_inducedEdges_le9 G C hC (U.erase x) 9 (fun v _ => hdeg v)
  have h2 := meet_split G C hC U x
  have h3 := meet_avoid C U
  rw [Finset.card_erase_of_mem hx] at h1
  omega

theorem cell50_9 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 9) : OpenCell9 G C hC 5 0 := by
  intro U hu ht hsp hb
  by_contra hgt
  push Not at hgt
  have h3 := avoid_hD G hC8 C hC U 0 ht (by norm_num) hsp
  have hD0 : hD 0 = 0 := by decide
  rw [hD0] at h3 hb
  have hn : ∀ x ∈ U, 7 ≤ (extNbrs C U x).card := fun x hx => by
    have := nx_lb9 G C hC.1 hdeg U x hx
    rw [hu] at this
    omega
  have hE : (inducedEdges G U).card ≤ 3 := by omega
  obtain ⟨v, hv, hv1⟩ := exists_erase_le1 G U hu hE
  obtain ⟨x, hxS, hinj, h01, h12, h23, h30⟩ :=
    pick_cycle G (U.erase v) (by rw [Finset.card_erase_of_mem hv, hu]) hv1
  exact c4_cyc G hC8 C hC U x (fun i => Finset.mem_of_mem_erase (hxS i)) hinj h01 h12 h23 h30
    (fun i => (hn _ (Finset.mem_of_mem_erase (hxS i))).trans' (by norm_num))

end K4D9F
end
