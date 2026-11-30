module

public import KGen.TutteBerge
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
  #21 `KGen.UnifiedAccounting`: Double counting and Tutte-Berge exterior edge bound.

  Main public results:
  - `extNbrs`, `inducedEdges`
  - `card_filter_avoid_U_le`: `(delGraph H U)` edges bounded by `T * (2 * T + 1)`
  - `tutte_berge_exists_strongClique`: existence of witness `U` with `U.card + T ≤ 2 * k - 1`
  - `card_edgeFinset_le_of_filter_decomp`: unified accounting for `U' ⊆ U`, `R = U \ U'`
  - `card_edgeFinset_le_of_decomp`: `U' = U` specialization for `LargeD_Step3`
-/

namespace KGen

open SimpleGraph

@[expose] public section

/-- External neighbors of `x` in `C` outside `U`. -/
def extNbrs {V : Type*} [Fintype V] [DecidableEq V]
    (C : Finset (Sym2 V)) (U : Finset V) (x : V) : Finset V :=
  Finset.univ.filter (fun w => w ∉ U ∧ s(x, w) ∈ C)

/-- Edges of `G` with both endpoints inside `U'`. -/
def inducedEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U' : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ U')

private lemma sum_card_filter_mem {V : Type*} [DecidableEq V]
    (E : Finset (Sym2 V)) (S : Finset V) :
    ∑ e ∈ E, (S.filter (fun x => x ∈ e)).card =
    ∑ x ∈ S, (E.filter (fun e => x ∈ e)).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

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

private lemma card_filter_U'_add_inducedEdges_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet)
    (U' : Finset V) (Δ : ℕ) (hΔ : ∀ x ∈ U', G.degree x ≤ Δ) :
    (C.filter (fun e => ∃ v ∈ e, v ∈ U')).card + (inducedEdges G U').card ≤ U'.card * Δ := by
  let E_G := G.edgeFinset.filter (fun e => ∃ v ∈ e, v ∈ U')
  let E_in := inducedEdges G U'
  let E_cross := E_G.filter (fun e => ¬ ∀ v ∈ e, v ∈ U')
  have hsubC : C.filter (fun e => ∃ v ∈ e, v ∈ U') ⊆ E_G := by
    intro e he
    obtain ⟨heC, hv⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr (hC e heC), hv⟩
  have hE_in_eq : E_in = E_G.filter (fun e => ∀ v ∈ e, v ∈ U') := by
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
    exact Finset.card_filter_add_card_filter_not (s := E_G) (p := fun e => ∀ v ∈ e, v ∈ U')
  have hsum_in : 2 * E_in.card ≤ ∑ e ∈ E_in, (U'.filter (fun x => x ∈ e)).card := by
    calc 2 * E_in.card = ∑ _e ∈ E_in, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ e ∈ E_in, (U'.filter (fun x => x ∈ e)).card := by
        refine Finset.sum_le_sum fun e he => ?_
        obtain ⟨heG, hall⟩ := Finset.mem_filter.mp he
        rcases e with ⟨a, b⟩
        have hadj : G.Adj a b := (G.mem_edgeFinset).mp heG
        have hne : a ≠ b := G.ne_of_adj hadj
        have haU : a ∈ U' := hall a (Sym2.mem_mk_left a b)
        have hbU : b ∈ U' := hall b (Sym2.mem_mk_right a b)
        have hsub2 : ({a, b} : Finset V) ⊆ U'.filter (fun x => x ∈ s(a, b)) := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨haU, Sym2.mem_mk_left _ _⟩
          · exact Finset.mem_filter.mpr ⟨hbU, Sym2.mem_mk_right _ _⟩
        have hcard2 : ({a, b} : Finset V).card = 2 := Finset.card_pair hne
        exact hcard2 ▸ Finset.card_le_card hsub2
  have hsum_cross : E_cross.card ≤ ∑ e ∈ E_cross, (U'.filter (fun x => x ∈ e)).card := by
    calc E_cross.card = ∑ _e ∈ E_cross, 1 := by simp
      _ ≤ ∑ e ∈ E_cross, (U'.filter (fun x => x ∈ e)).card := by
        refine Finset.sum_le_sum fun e he => ?_
        obtain ⟨heEG, _⟩ := Finset.mem_filter.mp he
        obtain ⟨_, v, hve, hvU⟩ := Finset.mem_filter.mp heEG
        exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvU, hve⟩⟩
  have hsum_G : ∑ e ∈ E_in, (U'.filter (fun x => x ∈ e)).card +
      ∑ e ∈ E_cross, (U'.filter (fun x => x ∈ e)).card =
      ∑ e ∈ E_G, (U'.filter (fun x => x ∈ e)).card := by
    rw [hE_in_eq]
    exact Finset.sum_filter_add_sum_filter_not (s := E_G) (p := fun e => ∀ v ∈ e, v ∈ U')
      (f := fun e => (U'.filter (fun x => x ∈ e)).card)
  have hdeg : ∑ e ∈ E_G, (U'.filter (fun x => x ∈ e)).card ≤ U'.card * Δ := by
    rw [sum_card_filter_mem]
    calc ∑ x ∈ U', (E_G.filter (fun e => x ∈ e)).card
        ≤ ∑ x ∈ U', G.degree x :=
          Finset.sum_le_sum fun x _ =>
            card_filter_mem_edgeFinset_le_degree G E_G (Finset.filter_subset _ _) x
      _ ≤ ∑ _x ∈ U', Δ := Finset.sum_le_sum fun x hx => hΔ x hx
      _ = U'.card * Δ := by simp
  have hleC := Finset.card_le_card hsubC
  change (C.filter (fun e => ∃ v ∈ e, v ∈ U')).card + E_in.card ≤ U'.card * Δ
  omega

private lemma card_filter_R_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet)
    (U U' : Finset V) (hU' : U' ⊆ U) :
    (C.filter (fun e => (∀ v ∈ e, v ∉ U') ∧ ∃ v ∈ e, v ∈ U \ U')).card ≤
      (∑ x ∈ U \ U', (extNbrs C U x).card) + (U \ U').card * ((U \ U').card - 1) / 2 := by
  let R := U \ U'
  let E_R := C.filter (fun e => (∀ v ∈ e, v ∉ U') ∧ ∃ v ∈ e, v ∈ R)
  let E_in := E_R.filter (fun e => ∀ v ∈ e, v ∈ U)
  let E_out := E_R.filter (fun e => ¬ ∀ v ∈ e, v ∈ U)
  have hpart : E_in.card + E_out.card = E_R.card :=
    Finset.card_filter_add_card_filter_not (s := E_R) (p := fun e => ∀ v ∈ e, v ∈ U)
  have hin_two : 2 * E_in.card ≤ R.card * (R.card - 1) := by
    calc 2 * E_in.card = ∑ _e ∈ E_in, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ e ∈ E_in, (R.filter (fun x => x ∈ e)).card := by
        refine Finset.sum_le_sum fun e he => ?_
        obtain ⟨heER, hallU⟩ := Finset.mem_filter.mp he
        obtain ⟨heC, ⟨hnotU', _⟩⟩ := Finset.mem_filter.mp heER
        rcases e with ⟨a, b⟩
        have hadj : G.Adj a b := hC _ heC
        have hne : a ≠ b := G.ne_of_adj hadj
        have haR : a ∈ R := Finset.mem_sdiff.mpr
          ⟨hallU a (Sym2.mem_mk_left a b), hnotU' a (Sym2.mem_mk_left a b)⟩
        have hbR : b ∈ R := Finset.mem_sdiff.mpr
          ⟨hallU b (Sym2.mem_mk_right a b), hnotU' b (Sym2.mem_mk_right a b)⟩
        have hsub2 : ({a, b} : Finset V) ⊆ R.filter (fun x => x ∈ s(a, b)) := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨haR, Sym2.mem_mk_left _ _⟩
          · exact Finset.mem_filter.mpr ⟨hbR, Sym2.mem_mk_right _ _⟩
        exact (Finset.card_pair hne) ▸ Finset.card_le_card hsub2
      _ = ∑ x ∈ R, (E_in.filter (fun e => x ∈ e)).card := sum_card_filter_mem E_in R
      _ ≤ ∑ x ∈ R, (R.erase x).card := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hsub : E_in.filter (fun e => x ∈ e) ⊆ (R.erase x).image (fun y => s(x, y)) := by
          intro e he
          obtain ⟨heIn, hxe⟩ := Finset.mem_filter.mp he
          obtain ⟨heER, hallU⟩ := Finset.mem_filter.mp heIn
          obtain ⟨heC, ⟨hnotU', _⟩⟩ := Finset.mem_filter.mp heER
          rcases e with ⟨a, b⟩
          have hadj : G.Adj a b := hC _ heC
          rcases Sym2.mem_iff.mp hxe with hx_eq | hx_eq
          · have hbR : b ∈ R := Finset.mem_sdiff.mpr
              ⟨hallU b (Sym2.mem_mk_right a b), hnotU' b (Sym2.mem_mk_right a b)⟩
            exact Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨(hx_eq ▸ hadj).ne.symm, hbR⟩,
              by rw [hx_eq]⟩
          · have haR : a ∈ R := Finset.mem_sdiff.mpr
              ⟨hallU a (Sym2.mem_mk_left a b), hnotU' a (Sym2.mem_mk_left a b)⟩
            exact Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨(hx_eq ▸ hadj.symm).ne.symm, haR⟩,
              by rw [hx_eq, Sym2.eq_swap]⟩
        exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
      _ = ∑ _x ∈ R, (R.card - 1) := by
        refine Finset.sum_congr rfl fun x hx => Finset.card_erase_of_mem hx
      _ = R.card * (R.card - 1) := by simp
  have hin_le : E_in.card ≤ R.card * (R.card - 1) / 2 := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    omega
  have hout_le : E_out.card ≤ ∑ x ∈ R, (extNbrs C U x).card := by
    calc E_out.card = ∑ _e ∈ E_out, 1 := by simp
      _ ≤ ∑ e ∈ E_out, (R.filter (fun x => x ∈ e)).card := by
        refine Finset.sum_le_sum fun e he => ?_
        obtain ⟨heER, _⟩ := Finset.mem_filter.mp he
        obtain ⟨_, ⟨_, x, hxe, hxR⟩⟩ := Finset.mem_filter.mp heER
        exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxR, hxe⟩⟩
      _ = ∑ x ∈ R, (E_out.filter (fun e => x ∈ e)).card := sum_card_filter_mem E_out R
      _ ≤ ∑ x ∈ R, (extNbrs C U x).card := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hxU : x ∈ U := (Finset.mem_sdiff.mp hx).1
        have hsub : E_out.filter (fun e => x ∈ e) ⊆ (extNbrs C U x).image (fun w => s(x, w)) := by
          intro e he
          obtain ⟨heOut, hxe⟩ := Finset.mem_filter.mp he
          obtain ⟨heER, hnotU⟩ := Finset.mem_filter.mp heOut
          obtain ⟨heC, _⟩ := Finset.mem_filter.mp heER
          push Not at hnotU
          obtain ⟨w, hwe, hwU⟩ := hnotU
          have hxw : x ≠ w := fun heq => hwU (heq ▸ hxU)
          rcases e with ⟨a, b⟩
          have heq_sw : s(a, b) = s(x, w) := by
            rcases Sym2.mem_iff.mp hxe with rfl | rfl <;>
            rcases Sym2.mem_iff.mp hwe with rfl | rfl
            · exact absurd rfl hxw
            · rfl
            · exact Sym2.eq_swap
            · exact absurd rfl hxw
          refine Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwU, ?_⟩,
            heq_sw.symm⟩
          exact heq_sw ▸ heC
        exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
  have _ := hU'
  change E_R.card ≤ (∑ x ∈ R, (extNbrs C U x).card) + R.card * (R.card - 1) / 2
  omega

section ClassicalBridge

open scoped Classical

private lemma card_delGraph_edges_le {V : Type*} [Fintype V]
    (H : SimpleGraph V) (U : Finset V) :
    (delGraph H U).edgeFinset.card ≤ compHalfSum H U * (2 * compHalfSum H U + 1) := by
  rw [card_edgeFinset_delGraph_eq_sum_components H U]
  calc ∑ c : (delGraph H U).ConnectedComponent, (induce c.supp (delGraph H U)).edgeFinset.card
      ≤ ∑ c : (delGraph H U).ConnectedComponent,
          (c.supp.ncard / 2) * (2 * compHalfSum H U + 1) := by
        refine Finset.sum_le_sum fun c _ => ?_
        let K := induce c.supp (delGraph H U)
        have hdeg_sum : ∑ v : c.supp, K.degree v = 2 * K.edgeFinset.card :=
          SimpleGraph.sum_degrees_eq_twice_card_edges K
        have hdeg_le : ∀ v : c.supp, K.degree v ≤ Fintype.card c.supp - 1 := fun v => by
          have hsub : K.neighborFinset v ⊆ Finset.univ.erase v := fun w hw =>
            Finset.mem_erase.mpr
              ⟨((K.mem_neighborFinset v w).mp hw).ne.symm, Finset.mem_univ w⟩
          calc K.degree v = (K.neighborFinset v).card := rfl
            _ ≤ (Finset.univ.erase v).card := Finset.card_le_card hsub
            _ = Fintype.card c.supp - 1 := Finset.card_erase_of_mem (Finset.mem_univ v)
        have htwo : 2 * K.edgeFinset.card ≤ Fintype.card c.supp * (Fintype.card c.supp - 1) := by
          calc 2 * K.edgeFinset.card = ∑ v : c.supp, K.degree v := hdeg_sum.symm
            _ ≤ ∑ _v : c.supp, (Fintype.card c.supp - 1) :=
              Finset.sum_le_sum fun v _ => hdeg_le v
            _ = Fintype.card c.supp * (Fintype.card c.supp - 1) := by simp
        have hncard : c.supp.ncard = Fintype.card c.supp := by
          rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
        let t := c.supp.ncard / 2
        have hm_le : Fintype.card c.supp ≤ 2 * t + 1 := by dsimp [t]; omega
        have hm1_le : Fintype.card c.supp - 1 ≤ 2 * t := by dsimp [t]; omega
        have hprod : Fintype.card c.supp * (Fintype.card c.supp - 1) ≤ (2 * t + 1) * (2 * t) :=
          Nat.mul_le_mul hm_le hm1_le
        have hmul : (2 * t + 1) * (2 * t) = 2 * (t * (2 * t + 1)) := by
          rw [Nat.mul_comm (2 * t + 1) (2 * t), Nat.mul_assoc]
        have hcomp : K.edgeFinset.card ≤ t * (2 * t + 1) := by omega
        have ht_le : t ≤ compHalfSum H U := by
          dsimp [t, compHalfSum]
          exact Finset.single_le_sum
            (f := fun x : (delGraph H U).ConnectedComponent => x.supp.ncard / 2)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
        exact hcomp.trans (Nat.mul_le_mul_left t (by omega))
    _ = compHalfSum H U * (2 * compHalfSum H U + 1) := by
        rw [← Finset.sum_mul]
        rfl

end ClassicalBridge

/-- Edges of `C` completely disjoint from `U` number at most `T * (2 * T + 1)`. -/
theorem card_filter_avoid_U_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet)
    (U : Finset V) :
    (C.filter (fun e => ∀ v ∈ e, v ∉ U)).card ≤
      compHalfSum (edgeInducedGraph G C hC) U *
        (2 * compHalfSum (edgeInducedGraph G C hC) U + 1) := by
  classical
  let H := edgeInducedGraph G C hC
  have hsub : C.filter (fun e => ∀ v ∈ e, v ∉ U) ⊆
      (delGraph H U).edgeFinset.image (Sym2.map Subtype.val) := by
    intro e he
    obtain ⟨heC, hall⟩ := Finset.mem_filter.mp he
    rcases e with ⟨a, b⟩
    have haU : a ∉ U := hall a (Sym2.mem_mk_left a b)
    have hbU : b ∉ U := hall b (Sym2.mem_mk_right a b)
    have heH : s(a, b) ∈ H.edgeFinset := by rw [edgeInducedGraph_edgeFinset]; exact heC
    have hadj : H.Adj a b := (H.mem_edgeFinset).mp heH
    have ha_del : a ∈ ((⊤ : H.Subgraph).deleteVerts (U : Set V)).verts := by
      simp [SimpleGraph.Subgraph.deleteVerts, haU]
    have hb_del : b ∈ ((⊤ : H.Subgraph).deleteVerts (U : Set V)).verts := by
      simp [SimpleGraph.Subgraph.deleteVerts, hbU]
    refine Finset.mem_image.mpr ⟨s(⟨a, ha_del⟩, ⟨b, hb_del⟩), ?_, rfl⟩
    rw [SimpleGraph.mem_edgeFinset]
    simpa [delGraph, SimpleGraph.Subgraph.deleteVerts] using ⟨haU, hbU, hadj⟩
  exact le_trans (Finset.card_le_card hsub) (Finset.card_image_le.trans (card_delGraph_edges_le H U))

/-- Existence of a Tutte-Berge witness `U` with `U.card + compHalfSum H U ≤ 2 * k - 1`. -/
theorem tutte_berge_exists_strongClique {V : Type*} [Fintype V]
    (G : SimpleGraph V) {k : ℕ} (hk : 3 ≤ k) (hC2k : IsC2kFree G k)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C) :
    ∃ U : Finset V,
      U.card + compHalfSum (edgeInducedGraph G C hC.1) U ≤ 2 * k - 1 := by
  obtain ⟨U, htb, _⟩ := tutte_berge_exists (edgeInducedGraph G C hC.1)
  have hm := matchingNumber_le_two_k_sub_one G hk hC2k C hC
  exact ⟨U, by omega⟩

/-- Unified accounting identity for any filter `U' ⊆ U` with remainder `R = U \ U'`. -/
theorem card_edgeFinset_le_of_filter_decomp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet)
    (U U' : Finset V) (hU' : U' ⊆ U)
    (Δ : ℕ) (hΔ : ∀ x ∈ U', G.degree x ≤ Δ) :
    C.card + (inducedEdges G U').card ≤
      U'.card * Δ +
      (∑ x ∈ U \ U', (extNbrs C U x).card) +
      (U \ U').card * ((U \ U').card - 1) / 2 +
      compHalfSum (edgeInducedGraph G C hC) U *
        (2 * compHalfSum (edgeInducedGraph G C hC) U + 1) := by
  let E1 := C.filter (fun e => ∃ v ∈ e, v ∈ U')
  let E2 := C.filter (fun e => (∀ v ∈ e, v ∉ U') ∧ ∃ v ∈ e, v ∈ U \ U')
  let E3 := C.filter (fun e => ∀ v ∈ e, v ∉ U)
  have h12 : E1.card + (C.filter (fun e => ¬ ∃ v ∈ e, v ∈ U')).card = C.card :=
    Finset.card_filter_add_card_filter_not (s := C) (p := fun e => ∃ v ∈ e, v ∈ U')
  have hrest : C.filter (fun e => ¬ ∃ v ∈ e, v ∈ U') = C.filter (fun e => ∀ v ∈ e, v ∉ U') := by
    ext e; simp
  have h23 : E2.card + E3.card = (C.filter (fun e => ∀ v ∈ e, v ∉ U')).card := by
    have hE2 : E2 = (C.filter (fun e => ∀ v ∈ e, v ∉ U')).filter (fun e => ∃ v ∈ e, v ∈ U \ U') := by
      ext e; simp [E2, Finset.mem_filter, and_assoc]
    have hE3 : E3 = (C.filter (fun e => ∀ v ∈ e, v ∉ U')).filter
        (fun e => ¬ ∃ v ∈ e, v ∈ U \ U') := by
      ext e
      simp only [E3, Finset.mem_filter, not_exists, not_and]
      constructor
      · intro ⟨heC, hallU⟩
        exact ⟨⟨heC, fun v hv hvU' => hallU v hv (hU' hvU')⟩,
          fun v hv hvR => hallU v hv (Finset.mem_sdiff.mp hvR).1⟩
      · rintro ⟨⟨heC, hallU'⟩, hnotR⟩
        refine ⟨heC, fun v hv hvU => ?_⟩
        by_cases hvU' : v ∈ U'
        · exact hallU' v hv hvU'
        · exact hnotR v hv (Finset.mem_sdiff.mpr ⟨hvU, hvU'⟩)
    rw [hE2, hE3]
    exact Finset.card_filter_add_card_filter_not
      (s := C.filter (fun e => ∀ v ∈ e, v ∉ U')) (p := fun e => ∃ v ∈ e, v ∈ U \ U')
  have hb1 := card_filter_U'_add_inducedEdges_le G C hC U' Δ hΔ
  have hb2 := card_filter_R_le G C hC U U' hU'
  have hb3 := card_filter_avoid_U_le G C hC U
  change E1.card + (inducedEdges G U').card ≤ U'.card * Δ at hb1
  change E2.card ≤ (∑ x ∈ U \ U', (extNbrs C U x).card) + (U \ U').card * ((U \ U').card - 1) / 2
    at hb2
  change E3.card ≤ compHalfSum (edgeInducedGraph G C hC) U *
    (2 * compHalfSum (edgeInducedGraph G C hC) U + 1) at hb3
  rw [hrest] at h12
  omega

/-- Specialization of `card_edgeFinset_le_of_filter_decomp` to `U' = U`. -/
theorem card_edgeFinset_le_of_decomp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet)
    (U : Finset V) (Δ : ℕ) (hΔ : ∀ x ∈ U, G.degree x ≤ Δ) :
    C.card + (inducedEdges G U).card ≤
      U.card * Δ +
      compHalfSum (edgeInducedGraph G C hC) U *
        (2 * compHalfSum (edgeInducedGraph G C hC) U + 1) := by
  have h := card_edgeFinset_le_of_filter_decomp G C hC U U Finset.Subset.rfl Δ hΔ
  simpa using h

end

end KGen
