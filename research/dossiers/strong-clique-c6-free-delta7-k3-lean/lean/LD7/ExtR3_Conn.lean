/-
  `LD7/ExtR3_Conn.lean`: Barrier 2 (`|U| ∈ {0, 1}`, `Δ = 7`) `ExtR3` connected `P₅`-free lemma
  (`PROOF_1D_D7.md` §3.1 Lemma D5(1)–(2)), split from `ExtR3_Nbhd` so every module stays `≤ 420` LOC.
  Forks `card_edgeFinset_eq_sum_components` from `LD8/P5Free.lean:45-100` and `P₄` partition from
  `LD8/P5FreeConn.lean:201-312`.
-/

import LD7.CaseU5_D7
import LD8.P5FreeConn
import LD8.P5Free

namespace LD7

open scoped Classical
open SimpleGraph CCKP43 LD3 LD8

lemma card_edgeFinset_eq_sum_components_d7 {W : Type*} [Fintype W] (G₀ : SimpleGraph W) :
    G₀.edgeFinset.card =
      ∑ c : G₀.ConnectedComponent, (G₀.induce c.supp).edgeFinset.card := by
  let Ec : G₀.ConnectedComponent → Finset (Sym2 W) := fun c =>
    G₀.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ c.supp
  have hE_eq : G₀.edgeFinset = Finset.univ.biUnion Ec := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Ec, Finset.mem_filter]
    constructor
    · intro he
      induction e using Sym2.ind with
      | _ x y =>
        have hadj : G₀.Adj x y := G₀.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)
        refine ⟨G₀.connectedComponentMk x, he, fun v hv => ?_⟩
        rw [Sym2.mem_iff] at hv
        rcases hv with rfl | rfl
        · rfl
        · exact (ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm
    · rintro ⟨_, he, _⟩
      exact he
  have hEc_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset G₀.ConnectedComponent)) Ec := by
    intro c₁ _ c₂ _ hne
    change Disjoint (Ec c₁) (Ec c₂)
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [Ec, Finset.mem_filter] at he₁ he₂
    induction e using Sym2.ind with
    | _ x y =>
      exact hne (ConnectedComponent.eq_of_common_vertex
        (he₁.2 x (Sym2.mem_mk_left x y)) (he₂.2 x (Sym2.mem_mk_left x y)))
  rw [hE_eq, Finset.card_biUnion hEc_disj]
  refine Finset.sum_congr rfl fun c _ => ?_
  symm
  refine Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : G₀.Adj x.1 y.1 := by
        simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] using he
      simp only [Ec, Finset.mem_filter, Sym2.map_mk, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet]
      refine ⟨hadj, fun v hv => ?_⟩
      rw [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · exact x.2
      · exact y.2
  · intro _ _ _ _ heq
    exact Sym2.map.injective Subtype.val_injective heq
  · intro e he
    simp only [Ec, Finset.mem_filter] at he
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : G₀.Adj x y := G₀.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he.1)
      refine ⟨s(⟨x, he.2 x (Sym2.mem_mk_left x y)⟩, ⟨y, he.2 y (Sym2.mem_mk_right x y)⟩),
        ?_, by simp⟩
      simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] using hadj

/-- **Lemma D5(1) (`PROOF_1D_D7.md` §3.1):** In an `ExtR3`-free graph `F`, every `4`-element subset
    of `F.neighborFinset v` induces at most `3` edges. -/
lemma extR3_four_set_edges_le_three {W : Type*} [Fintype W] {F : SimpleGraph W}
    (hExt : IsExtR3Free F) (v : W) {S₀ : Finset W}
    (hS₀_sub : S₀ ⊆ F.neighborFinset v) (hS₀_card : S₀.card = 4) :
    (F.induce (S₀ : Set W)).edgeFinset.card ≤ 3 := by
  have hv_not : v ∉ S₀ := fun hv =>
    F.loopless.irrefl v ((F.mem_neighborFinset v v).mp (hS₀_sub hv))
  let C₀ := insert v S₀
  have hC₀_card : C₀.card = 5 := by rw [Finset.card_insert_of_notMem hv_not, hS₀_card]
  have hle7 := (hExt C₀ hC₀_card).1
  let Ev : Finset (Sym2 (C₀ : Set W)) :=
    S₀.attach.image fun w => s(⟨v, Finset.mem_insert_self v S₀⟩, ⟨w.1, Finset.mem_insert_of_mem w.2⟩)
  let ES : Finset (Sym2 (C₀ : Set W)) :=
    (F.induce (S₀ : Set W)).edgeFinset.image
      (Sym2.map fun w => ⟨w.1, Finset.mem_insert_of_mem w.2⟩)
  have hEv_sub : Ev ⊆ (F.induce (C₀ : Set W)).edgeFinset := by
    intro e he
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp he
    have hadj : F.Adj v w.1 := (F.mem_neighborFinset v w.1).mp (hS₀_sub w.2)
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact hadj
  have hES_sub : ES ⊆ (F.induce (C₀ : Set W)).edgeFinset := by
    intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    induction e' using Sym2.ind with
    | _ x y =>
      have hadj : F.Adj x.1 y.1 := by
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he'
        exact he'
      rw [Sym2.map_mk, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact hadj
  have hdisj : Disjoint Ev ES := by
    rw [Finset.disjoint_left]
    intro e hev hes
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hev
    obtain ⟨e', _, he_eq⟩ := Finset.mem_image.mp hes
    induction e' using Sym2.ind with
    | _ x y =>
      rw [Sym2.map_mk, Sym2.eq_iff] at he_eq
      rcases he_eq with ⟨h1, _⟩ | ⟨_, h2⟩
      · have hveq : (x.1 : W) = v := congrArg (fun z : C₀ => z.1) h1
        exact hv_not (hveq ▸ x.2)
      · have hveq : (y.1 : W) = v := congrArg (fun z : C₀ => z.1) h2
        exact hv_not (hveq ▸ y.2)
  have hEv_card : Ev.card = 4 := by
    rw [Finset.card_image_of_injective _ (fun x y h => by
      rw [Sym2.eq_iff] at h
      rcases h with ⟨_, hxy⟩ | ⟨hx, _⟩
      · exact Subtype.ext (congrArg (fun z : C₀ => z.1) hxy)
      · have h1 : v = y.1 := congrArg (fun z : C₀ => z.1) hx
        exact absurd (h1.symm ▸ y.2) hv_not),
      Finset.card_attach, hS₀_card]
  have hES_card : ES.card = (F.induce (S₀ : Set W)).edgeFinset.card := by
    refine Finset.card_image_of_injective _ (Sym2.map.injective ?_)
    intro x y h; exact Subtype.ext (congrArg (fun z : C₀ => z.1) h)
  have hsum := Finset.card_le_card (Finset.union_subset hEv_sub hES_sub)
  rw [Finset.card_union_of_disjoint hdisj, hEv_card, hES_card] at hsum
  omega

private lemma false_of_p5_nbhd {W : Type*} {K : SimpleGraph W} (hP5 : IsP5Free K)
    (u₀ u₁ u₂ u₃ u₄ : W)
    (h01 : u₀ ≠ u₁) (h02 : u₀ ≠ u₂) (h03 : u₀ ≠ u₃) (h04 : u₀ ≠ u₄)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h14 : u₁ ≠ u₄)
    (h23 : u₂ ≠ u₃) (h24 : u₂ ≠ u₄) (h34 : u₃ ≠ u₄)
    (e01 : K.Adj u₀ u₁) (e12 : K.Adj u₁ u₂) (e23 : K.Adj u₂ u₃) (e34 : K.Adj u₃ u₄) : False := by
  apply hP5
  refine ⟨u₀, u₁, u₂, u₃, u₄, ?_, e01, e12, e23, e34⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true]
  exact ⟨⟨h01, h02, h03, h04⟩, ⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩

private lemma exists_adj_crossing_nbhd {W : Type*} {K : SimpleGraph W} (hconn : K.Preconnected)
    (A : Finset W) {a₀ b₀ : W} (ha₀ : a₀ ∈ A) (hb₀ : b₀ ∉ A) :
    ∃ a ∈ A, ∃ b ∉ A, K.Adj a b := by
  obtain ⟨p⟩ := hconn a₀ b₀
  have hwalk : ∀ {u v : W} (q : K.Walk u v), u ∈ A → v ∉ A → ∃ a ∈ A, ∃ b ∉ A, K.Adj a b := by
    intro u v q
    induction q with
    | nil => intro hu hv; exact absurd hu hv
    | @cons u w v hadj _ ih =>
      intro hu hv
      by_cases hw : w ∈ A
      · exact ih hw hv
      · exact ⟨u, hu, w, hw, hadj⟩
  exact hwalk p ha₀ hb₀

/-- **Lemma D5(2) (`PROOF_1D_D7.md` §3.1):** Connected `P₅`-free graph `K` on `m ≠ 3` vertices
    where every `4`-subset has `≤ 3` edges satisfies `|E(K)| + 1 ≤ m`. -/
lemma extR3_conn_edges_le_pred {W : Type*} [Fintype W] {K : SimpleGraph W}
    (hconn : K.Connected) (hP5 : IsP5Free K)
    (h4 : ∀ S₀ : Finset W, S₀.card = 4 → (K.induce (S₀ : Set W)).edgeFinset.card ≤ 3)
    (hne3 : Fintype.card W ≠ 3) (hpos : 1 ≤ Fintype.card W) :
    K.edgeFinset.card + 1 ≤ Fintype.card W := by
  rcases (by omega : Fintype.card W = 1 ∨ Fintype.card W = 2 ∨ Fintype.card W = 4 ∨
      5 ≤ Fintype.card W) with hm1 | hm2 | hm4 | hm5
  · have hk2 := K.card_edgeFinset_le_card_choose_two
    rw [hm1] at hk2; have hc : Nat.choose 1 2 = 0 := by decide
    omega
  · have hk2 := K.card_edgeFinset_le_card_choose_two
    rw [hm2] at hk2; have hc : Nat.choose 2 2 = 1 := by decide
    omega
  · have h3 := h4 Finset.univ (by rw [Finset.card_univ, hm4])
    have hle : K.edgeFinset.card ≤ (K.induce ((Finset.univ : Finset W) : Set W)).edgeFinset.card := by
      refine Finset.card_le_card_of_injOn
        (Sym2.map fun x : W => (⟨x, Finset.mem_univ x⟩ : (Finset.univ : Finset W))) ?_ ?_
      · intro e he
        induction e using Sym2.ind with
        | _ x y =>
          have hadj : K.Adj x y := K.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)
          rw [Sym2.map_mk, Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
          exact hadj
      · intro e₁ _ e₂ _ heq
        exact Sym2.map.injective (fun x y h => congrArg (fun z : (Finset.univ : Finset W) => z.1) h) heq
    omega
  · by_cases hP4 : IsP4Free K
    · have hpred := conn_p4free_edges_le_pred hconn hP4 hm5
      omega
    · unfold IsP4Free at hP4
      push Not at hP4
      obtain ⟨a, b, c, d, hnd, hab, hbc, hcd⟩ := hP4
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true] at hnd
      obtain ⟨⟨hab_ne, hac_ne, had_ne⟩, ⟨hbc_ne, hbd_ne⟩, hcd_ne⟩ :
          (a ≠ b ∧ a ≠ c ∧ a ≠ d) ∧ (b ≠ c ∧ b ≠ d) ∧ c ≠ d := hnd
      let S₀ : Finset W := {a, b, c, d}
      let Z : Finset W := Finset.univ \ S₀
      let Z₁ : Finset W := Z.filter fun z => K.Adj z b ∨ K.Adj z c
      have hz_ne : ∀ z ∈ Z, z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ z ≠ d := fun z hz => by
        have hzS : z ∉ S₀ := (Finset.mem_sdiff.mp hz).2
        exact ⟨fun h => hzS (by simp [S₀, h]), fun h => hzS (by simp [S₀, h]),
          fun h => hzS (by simp [S₀, h]), fun h => hzS (by simp [S₀, h])⟩
      have hz_na : ∀ z ∈ Z, ¬ K.Adj z a := fun z hz hza => by
        obtain ⟨hza', hzb', hzc', hzd'⟩ := hz_ne z hz
        exact false_of_p5_nbhd hP5 z a b c d hza' hzb' hzc' hzd' hab_ne hac_ne had_ne hbc_ne hbd_ne hcd_ne
          hza hab hbc hcd
      have hz_nd : ∀ z ∈ Z, ¬ K.Adj z d := fun z hz hzd => by
        obtain ⟨hza', hzb', hzc', hzd'⟩ := hz_ne z hz
        exact false_of_p5_nbhd hP5 a b c d z hab_ne hac_ne had_ne (Ne.symm hza') hbc_ne hbd_ne (Ne.symm hzb')
          hcd_ne (Ne.symm hzc') (Ne.symm hzd') hab hbc hcd hzd.symm
      have hz_nbc : ∀ z ∈ Z, ¬ (K.Adj z b ∧ K.Adj z c) := fun z hz ⟨hzb, hzc⟩ => by
        obtain ⟨hza', hzb', hzc', hzd'⟩ := hz_ne z hz
        exact false_of_p5_nbhd hP5 a b z c d hab_ne (Ne.symm hza') hac_ne had_ne (Ne.symm hzb') hbc_ne hbd_ne
          hzc' hzd' hcd_ne hab hzb.symm hzc hcd
      have hz1_Z : ∀ z ∈ Z₁, ∀ z' ∈ Z, ¬ K.Adj z z' := fun z hz z' hz' hzz' => by
        have hne : z ≠ z' := K.ne_of_adj hzz'
        have hzZ : z ∈ Z := (Finset.mem_filter.mp hz).1
        obtain ⟨hza, hzb, hzc, hzd⟩ := hz_ne z hzZ
        obtain ⟨hz'a, hz'b, hz'c, hz'd⟩ := hz_ne z' hz'
        rcases (Finset.mem_filter.mp hz).2 with hzb_adj | hzc_adj
        · exact false_of_p5_nbhd hP5 z' z b c d (Ne.symm hne) hz'b hz'c hz'd hzb hzc hzd hbc_ne hbd_ne hcd_ne
            hzz'.symm hzb_adj hbc hcd
        · exact false_of_p5_nbhd hP5 a b c z z' hab_ne hac_ne (Ne.symm hza) (Ne.symm hz'a)
            hbc_ne (Ne.symm hzb) (Ne.symm hz'b) (Ne.symm hzc) (Ne.symm hz'c) hne hab hbc hzc_adj.symm hzz'
      have hZ_eq_Z1 : Z = Z₁ := by
        refine Finset.eq_of_subset_of_card_le ?_ (Finset.card_le_card (Finset.filter_subset _ Z))
        intro z₀ hz₀
        by_contra hz₀1
        let A := S₀ ∪ Z₁
        have haA : a ∈ A := Finset.mem_union_left Z₁ (by simp [S₀])
        have hz₀A : z₀ ∉ A := by
          simp only [A, Finset.mem_union, not_or]
          exact ⟨(Finset.mem_sdiff.mp hz₀).2, hz₀1⟩
        obtain ⟨p, hpA, q, hqA, hpq⟩ := exists_adj_crossing_nbhd hconn.preconnected A haA hz₀A
        have hqS : q ∉ S₀ := fun h => hqA (Finset.mem_union_left Z₁ h)
        have hqZ1 : q ∉ Z₁ := fun h => hqA (Finset.mem_union_right S₀ h)
        have hqZ : q ∈ Z := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hqS⟩
        rcases Finset.mem_union.mp hpA with hpS | hpZ1
        · simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hpS
          rcases hpS with rfl | rfl | rfl | rfl
          · exact hz_na q hqZ hpq.symm
          · exact hqZ1 (Finset.mem_filter.mpr ⟨hqZ, Or.inl hpq.symm⟩)
          · exact hqZ1 (Finset.mem_filter.mpr ⟨hqZ, Or.inr hpq.symm⟩)
          · exact hz_nd q hqZ hpq.symm
        · exact hz1_Z p hpZ1 q hqZ hpq
      have hS0_card : S₀.card = 4 := by
        simp only [S₀]
        rw [Finset.card_insert_of_notMem (by simp [hab_ne, hac_ne, had_ne]),
          Finset.card_insert_of_notMem (by simp [hbc_ne, hbd_ne]),
          Finset.card_insert_of_notMem (by simp [hcd_ne]), Finset.card_singleton]
      have hZ_card : Z.card = Fintype.card W - 4 := by
        have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S₀)
        rw [Finset.card_univ, hS0_card] at h
        change Z.card + 4 = Fintype.card W at h
        omega
      let E_S0 := K.edgeFinset.filter fun e => ∀ x ∈ e, x ∈ S₀
      let E_Z := K.edgeFinset.filter fun e => ∃ z ∈ Z, z ∈ e
      have hE_cov : K.edgeFinset ⊆ E_S0 ∪ E_Z := by
        intro e he
        induction e using Sym2.ind with
        | _ x y =>
          by_cases hx : x ∈ S₀ <;> by_cases hy : y ∈ S₀
          · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, fun z hz => ?_⟩)
            rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨he, y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩, Sym2.mem_mk_right x y⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨he, x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩, Sym2.mem_mk_left x y⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨he, x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩, Sym2.mem_mk_left x y⟩)
      have hEZ_le : E_Z.card ≤ Z.card := by
        let f : W → Sym2 W := fun z => if K.Adj z b then s(z, b) else s(z, c)
        have hsub : E_Z ⊆ Z.image f := by
          intro e he
          obtain ⟨heK, z, hzZ, hz_mem⟩ := Finset.mem_filter.mp he
          have hzZ1 : z ∈ Z₁ := hZ_eq_Z1 ▸ hzZ
          induction e using Sym2.ind with
          | _ x y =>
            have hadj : K.Adj x y := K.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp heK)
            have hpair : ∀ w : W, s(z, w) = s(x, y) → K.Adj z w → w ∈ S₀ := fun w _ hzw => by
              by_contra hwS
              exact hz1_Z z hzZ1 w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwS⟩) hzw
            rcases Sym2.mem_iff.mp hz_mem with rfl | rfl
            · have hyS := hpair y rfl hadj
              simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hyS
              rcases hyS with rfl | rfl | rfl | rfl
              · exact absurd hadj (hz_na z hzZ)
              · exact Finset.mem_image.mpr ⟨z, hzZ, by simp [f, hadj]⟩
              · have hnb : ¬ K.Adj z b := fun hb => hz_nbc z hzZ ⟨hb, hadj⟩
                exact Finset.mem_image.mpr ⟨z, hzZ, by simp [f, hnb]⟩
              · exact absurd hadj (hz_nd z hzZ)
            · have hxS := hpair x Sym2.eq_swap hadj.symm
              simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hxS
              rcases hxS with rfl | rfl | rfl | rfl
              · exact absurd hadj.symm (hz_na z hzZ)
              · exact Finset.mem_image.mpr ⟨z, hzZ, by simp [f, hadj.symm, Sym2.eq_swap]⟩
              · have hnb : ¬ K.Adj z b := fun hb => hz_nbc z hzZ ⟨hb, hadj.symm⟩
                exact Finset.mem_image.mpr ⟨z, hzZ, by simp [f, hnb, Sym2.eq_swap]⟩
              · exact absurd hadj.symm (hz_nd z hzZ)
        exact (Finset.card_le_card hsub).trans Finset.card_image_le
      have hES0_le : E_S0.card ≤ 3 := by
        have h3 := h4 S₀ hS0_card
        have hsub : E_S0 ⊆ (K.induce (S₀ : Set W)).edgeFinset.image (Sym2.map Subtype.val) := by
          intro e he
          have he' := Finset.mem_filter.mp he
          induction e using Sym2.ind with
          | _ x y =>
            have hx : x ∈ S₀ := he'.2 x (Sym2.mem_mk_left x y)
            have hy : y ∈ S₀ := he'.2 y (Sym2.mem_mk_right x y)
            have hadj : K.Adj x y := K.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he'.1)
            refine Finset.mem_image.mpr ⟨s(⟨x, hx⟩, ⟨y, hy⟩), ?_, rfl⟩
            rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
            exact hadj
        have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
        omega
      have hsum_le : K.edgeFinset.card ≤ E_S0.card + E_Z.card :=
        (Finset.card_le_card hE_cov).trans (Finset.card_union_le E_S0 E_Z)
      omega

end LD7
