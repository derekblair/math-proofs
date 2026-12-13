module

public import D6.Core.Budget_A
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Linarith

/-!
# D6.Core.Budget_B

Master budget equality and inequality (`lemma3_budget_eq`, `lemma3_master_budget`),
`S-O` bridge edge count (`lemma4_b_all_eq`), and 2-hop bound on `|O|` (`lemma4_O_bound`).
-/

namespace D6

open scoped Classical
open SimpleGraph Finset

@[expose] public section

private noncomputable def degS_01 {Δ T : ℕ} (w : ReducedWitness Δ T) (s : Fin w.n') : ℕ :=
  ((w.G'.neighborFinset s).filter fun v => v.1 < 2).card

private lemma sum_degS_01 {Δ T : ℕ} (w : ReducedWitness Δ T) :
    (∑ s ∈ S_set w, degS_01 w s) = (w.r₀ - 2) + k11_count w := by
  have h0_lt : 0 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  have h1_lt : 1 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  let v0 : Fin w.n' := ⟨0, h0_lt⟩
  let v1 : Fin w.n' := ⟨1, h1_lt⟩
  have hk11_eq : k11_count w = ((S_set w).filter fun s => w.G'.Adj v0 s ∧ w.G'.Adj v1 s).card := by
    unfold k11_count
    congr 1
    ext s
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter, mem_S_set]
    constructor
    · rintro ⟨h0, h1⟩
      have hs0 : s.1 ≠ 0 := fun hz => w.G'.ne_of_adj h0 (Fin.ext hz).symm
      have hs1 : s.1 ≠ 1 := fun hz => w.G'.ne_of_adj h1 (Fin.ext hz).symm
      have hslt : s.1 < w.r₀ := by
        by_contra hge
        exact (w.hR₀_out s (by omega)).1 h0
      exact ⟨⟨by omega, hslt⟩, h0, h1⟩
    · rintro ⟨_, h0, h1⟩
      exact ⟨h0, h1⟩
  have hterm : ∀ s ∈ S_set w, degS_01 w s =
      1 + if w.G'.Adj v0 s ∧ w.G'.Adj v1 s then 1 else 0 := by
    intro s hs
    obtain ⟨hs2, hsr0⟩ := mem_S_set.mp hs
    have hor := w.hR₀_in s hs2 hsr0
    have hset : (w.G'.neighborFinset s).filter (fun v => v.1 < 2) =
        if w.G'.Adj v0 s ∧ w.G'.Adj v1 s then {v0, v1}
        else if w.G'.Adj v0 s then {v0} else {v1} := by
      ext v
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      by_cases hadj : w.G'.Adj v0 s ∧ w.G'.Adj v1 s
      · rw [if_pos hadj]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hv2⟩
          have : v.1 = 0 ∨ v.1 = 1 := by omega
          rcases this with h0 | h1
          · exact Or.inl (Fin.ext h0)
          · exact Or.inr (Fin.ext h1)
        · rintro (hv | hv)
          · rw [hv]; exact ⟨hadj.1.symm, by simp [v0]⟩
          · rw [hv]; exact ⟨hadj.2.symm, by simp [v1]⟩
      · simp only [hadj, ↓reduceIte]
        by_cases h0 : w.G'.Adj v0 s
        · have h1n : ¬ w.G'.Adj v1 s := fun h1 => hadj ⟨h0, h1⟩
          simp only [h0, ↓reduceIte, Finset.mem_singleton]
          constructor
          · rintro ⟨hsv, hv2⟩
            have : v.1 = 0 ∨ v.1 = 1 := by omega
            rcases this with hv0 | hv1
            · exact Fin.ext hv0
            · exact absurd ((Fin.ext hv1 : v = v1) ▸ hsv.symm) h1n
          · rintro rfl; exact ⟨h0.symm, by simp [v0]⟩
        · have h1 : w.G'.Adj v1 s := hor.resolve_left h0
          simp only [h0, ↓reduceIte, Finset.mem_singleton]
          constructor
          · rintro ⟨hsv, hv2⟩
            have : v.1 = 0 ∨ v.1 = 1 := by omega
            rcases this with hv0 | hv1
            · exact absurd ((Fin.ext hv0 : v = v0) ▸ hsv.symm) h0
            · exact Fin.ext hv1
          · rintro rfl; exact ⟨h1.symm, by simp [v1]⟩
    rw [degS_01, hset]
    have hv01 : v0 ≠ v1 := by intro h; have := congrArg Fin.val h; simp [v0, v1] at this
    split_ifs <;> simp [Finset.card_pair hv01]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      S_set_card, hk11_eq, ← Finset.sum_filter]
  simp

lemma lemma4_b_all_eq {Δ T : ℕ} (w : ReducedWitness Δ T) :
    b_all w + 2 * a_S w + s_S Δ w + k11_count w + (w.r₀ - 2) = (w.r₀ - 2) * Δ := by
  have hdeg_split : ∀ s ∈ S_set w,
      w.G'.degree s = degS_01 w s + (w.G'.neighborFinset s ∩ S_set w).card + degS_O w s := by
    intro s _
    rw [← w.G'.card_neighborFinset_eq_degree]
    let A := (w.G'.neighborFinset s).filter fun v => v.1 < 2
    let B := w.G'.neighborFinset s ∩ S_set w
    let C := w.G'.neighborFinset s ∩ O_set w
    have hunion : w.G'.neighborFinset s = A ∪ B ∪ C := by
      ext v
      simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_inter, mem_S_set, mem_O_set]
      constructor
      · intro hv
        by_cases h2 : v.1 < 2
        · exact Or.inl (Or.inl ⟨hv, h2⟩)
        · by_cases hr : v.1 < w.r₀
          · exact Or.inl (Or.inr ⟨hv, by omega, hr⟩)
          · exact Or.inr ⟨hv, by omega⟩
      · rintro ((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩) <;> exact hv
    have hdAB : Disjoint A B := Finset.disjoint_left.mpr fun v h1 h2 => by
      have ha := (Finset.mem_filter.mp h1).2
      have hb := (mem_S_set.mp (Finset.mem_inter.mp h2).2).1
      omega
    have hdABC : Disjoint (A ∪ B) C := Finset.disjoint_left.mpr fun v h1 h2 => by
      have hc := mem_O_set.mp (Finset.mem_inter.mp h2).2
      rcases Finset.mem_union.mp h1 with hA | hB
      · have ha := (Finset.mem_filter.mp hA).2; have := w.hr₀_ge; omega
      · have hb := (mem_S_set.mp (Finset.mem_inter.mp hB).2).2; omega
    conv_lhs => rw [hunion, Finset.card_union_of_disjoint hdABC, Finset.card_union_of_disjoint hdAB]
    rfl
  have hsum_deg : ∑ s ∈ S_set w, w.G'.degree s =
      ((w.r₀ - 2) + k11_count w) + 2 * a_S w + b_all w := by
    rw [Finset.sum_congr rfl hdeg_split, Finset.sum_add_distrib, Finset.sum_add_distrib,
        sum_degS_01, sum_S_deg_S_eq_twice_aS, sum_degS_O_eq_b_all]
  have hsum_sS : s_S Δ w + ∑ s ∈ S_set w, w.G'.degree s = (w.r₀ - 2) * Δ := by
    unfold s_S
    rw [← Finset.sum_add_distrib]
    have hconst : ∀ s ∈ S_set w, (Δ - w.G'.degree s) + w.G'.degree s = Δ := fun s _ => by
      have := w.hmaxDeg s; omega
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, S_set_card]
  omega

private lemma adj_lt2_other_in_S {Δ T : ℕ} (w : ReducedWitness Δ T)
    {x y : Fin w.n'} (hxy : w.G'.Adj x y) (hx2 : x.1 < 2)
    (hne_seed : s(x, y) ≠ s(⟨0, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩,
                            ⟨1, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩)) :
    y ∈ S_set w := by
  have hy_lt : y.1 < w.r₀ := by
    by_contra hy_ge
    have hno := w.hR₀_out y (by omega)
    have : x.1 = 0 ∨ x.1 = 1 := by omega
    rcases this with hx0 | hx1
    · exact hno.1 ((Fin.ext hx0 : x = ⟨0, _⟩) ▸ hxy)
    · exact hno.2 ((Fin.ext hx1 : x = ⟨1, _⟩) ▸ hxy)
  have hy2 : 2 ≤ y.1 := by
    by_contra hy2
    apply hne_seed
    have hxy_ne : x.1 ≠ y.1 := fun h => w.G'.ne_of_adj hxy (Fin.ext h)
    have hx01 : x.1 = 0 ∨ x.1 = 1 := by omega
    have hy01 : y.1 = 0 ∨ y.1 = 1 := by omega
    rcases hx01 with hx0 | hx1 <;> rcases hy01 with hy0 | hy1
    · exact absurd (hx0.trans hy0.symm) hxy_ne
    · rw [Sym2.eq_iff]; exact Or.inl ⟨Fin.ext hx0, Fin.ext hy1⟩
    · rw [Sym2.eq_iff]; exact Or.inr ⟨Fin.ext hx1, Fin.ext hy0⟩
    · exact absurd (hx1.trans hy1.symm) hxy_ne
  exact mem_S_set.mpr ⟨hy2, hy_lt⟩

private lemma edgesMeetR0_card_eq {Δ T : ℕ} (w : ReducedWitness Δ T) :
    (edgesMeetR0 w).card = (w.r₀ - 1) + k11_count w + a_S w + b_all w := by
  have h0_lt : 0 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  have h1_lt : 1 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  let v0 : Fin w.n' := ⟨0, h0_lt⟩
  let v1 : Fin w.n' := ⟨1, h1_lt⟩
  let E01_S := w.G'.edgeFinset.filter fun e =>
    (∃ z ∈ ({v0, v1} : Finset (Fin w.n')), z ∈ e) ∧ (∃ s ∈ S_set w, s ∈ e)
  let E_S := w.G'.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S_set w
  let E_SO := w.G'.edgeFinset.filter fun e =>
    (∃ s ∈ S_set w, s ∈ e) ∧ (∃ o ∈ O_set w, o ∈ e)
  have he_seed : s(v0, v1) ∈ edgesMeetR0 w := Finset.mem_filter.mpr
    ⟨SimpleGraph.mem_edgeFinset.mpr ((w.G'.mem_edgeSet).mp (w.hclique.subset_edges _ w.hseed_mem)),
     ⟨v0, Sym2.mem_mk_left v0 v1, by have := w.hr₀_ge; simp [v0]; omega⟩⟩
  have hnot01 : ∀ z : Fin w.n', z ∈ ({v0, v1} : Finset (Fin w.n')) ↔ z.1 < 2 := fun z => by
    simp only [Finset.mem_insert, Finset.mem_singleton, v0, v1, Fin.ext_iff]; omega
  have hpart : edgesMeetR0 w = insert s(v0, v1) (E01_S ∪ E_S ∪ E_SO) := by
    ext e
    constructor
    · intro he
      rcases Finset.mem_filter.mp he with ⟨heG, ⟨u, hue, hu_r0⟩⟩
      obtain ⟨a, b, rfl⟩ := sym2_exists_pair e
      have hadj : w.G'.Adj a b := (w.G'.mem_edgeSet).mp (SimpleGraph.mem_edgeFinset.mp heG)
      by_cases hseed : s(a, b) = s(v0, v1)
      · rw [hseed]; exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem ?_
        by_cases ha2 : a.1 < 2
        · have hbS := adj_lt2_other_in_S w hadj ha2 hseed
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨heG, ⟨a, (hnot01 a).mpr ha2, Sym2.mem_mk_left a b⟩,
              ⟨b, hbS, Sym2.mem_mk_right a b⟩⟩))
        · by_cases hb2 : b.1 < 2
          · have haS := adj_lt2_other_in_S w hadj.symm hb2 (by rw [Sym2.eq_swap]; exact hseed)
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr
              ⟨heG, ⟨b, (hnot01 b).mpr hb2, Sym2.mem_mk_right a b⟩,
                ⟨a, haS, Sym2.mem_mk_left a b⟩⟩))
          · by_cases haS : a.1 < w.r₀
            · by_cases hbS : b.1 < w.r₀
              · refine Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨heG, fun v hv => ?_⟩))
                simp only [Sym2.mem_iff] at hv
                rcases hv with rfl | rfl <;> exact mem_S_set.mpr ⟨by omega, by assumption⟩
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
                  ⟨heG, ⟨a, mem_S_set.mpr ⟨by omega, haS⟩, Sym2.mem_mk_left a b⟩,
                    ⟨b, mem_O_set.mpr (by omega), Sym2.mem_mk_right a b⟩⟩)
            · have hbS : b.1 < w.r₀ := by
                simp only [Sym2.mem_iff] at hue
                rcases hue with rfl | rfl <;> omega
              exact Finset.mem_union_right _ (Finset.mem_filter.mpr
                ⟨heG, ⟨b, mem_S_set.mpr ⟨by omega, hbS⟩, Sym2.mem_mk_right a b⟩,
                  ⟨a, mem_O_set.mpr (by omega), Sym2.mem_mk_left a b⟩⟩)
    · intro he
      rcases Finset.mem_insert.mp he with rfl | he_rest
      · exact he_seed
      · obtain ⟨a, b, rfl⟩ := sym2_exists_pair e
        rcases Finset.mem_union.mp he_rest with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · rcases Finset.mem_filter.mp h1 with ⟨heG, _, ⟨s, hsS, hse⟩⟩
            exact Finset.mem_filter.mpr ⟨heG, s, hse, (mem_S_set.mp hsS).2⟩
          · rcases Finset.mem_filter.mp h2 with ⟨heG, hall⟩
            exact Finset.mem_filter.mpr ⟨heG, a, Sym2.mem_mk_left a b,
              (mem_S_set.mp (hall a (Sym2.mem_mk_left a b))).2⟩
        · rcases Finset.mem_filter.mp h3 with ⟨heG, ⟨s, hsS, hse⟩, _⟩
          exact Finset.mem_filter.mpr ⟨heG, s, hse, (mem_S_set.mp hsS).2⟩
  have hd_seed : s(v0, v1) ∉ E01_S ∪ E_S ∪ E_SO := fun h => by
    have hlt2 : ∀ z ∈ s(v0, v1), z.1 < 2 := fun z hz => by
      simp only [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> simp [v0, v1]
    rcases Finset.mem_union.mp h with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · rcases (Finset.mem_filter.mp h1).2.2 with ⟨s, hsS, hse⟩
        have := (mem_S_set.mp hsS).1; have := hlt2 s hse; omega
      · have hs := (Finset.mem_filter.mp h2).2 v0 (Sym2.mem_mk_left v0 v1)
        have := (mem_S_set.mp hs).1; simp [v0] at this
    · rcases (Finset.mem_filter.mp h3).2.1 with ⟨s, hsS, hse⟩
      have := (mem_S_set.mp hsS).1; have := hlt2 s hse; omega
  have hd12 : Disjoint E01_S E_S := Finset.disjoint_left.mpr fun e h1 h2 => by
    rcases (Finset.mem_filter.mp h1).2.1 with ⟨z, hzP, hze⟩
    have hzS := (Finset.mem_filter.mp h2).2 z hze
    have := (hnot01 z).mp hzP; have := (mem_S_set.mp hzS).1; omega
  have hd123 : Disjoint (E01_S ∪ E_S) E_SO := Finset.disjoint_left.mpr fun e h12 h3 => by
    rcases (Finset.mem_filter.mp h3).2.2 with ⟨o, hoO, hoe⟩
    have ho_ge := mem_O_set.mp hoO
    have he_lt_r0 : ∀ v ∈ e, v.1 < w.r₀ := by
      rcases Finset.mem_union.mp h12 with h1 | h2
      · obtain ⟨a, b, rfl⟩ := sym2_exists_pair e
        rcases (Finset.mem_filter.mp h1).2 with ⟨⟨z, hzP, hze⟩, ⟨s, hsS, hse⟩⟩
        have hz_lt : z.1 < w.r₀ := by have := (hnot01 z).mp hzP; have := w.hr₀_ge; omega
        have hs_lt := (mem_S_set.mp hsS).2
        have hzs : z ≠ s := fun h => by
          have hz2 := (hnot01 z).mp hzP
          have hs2 := (mem_S_set.mp hsS).1
          subst h; omega
        intro v hv
        simp only [Sym2.mem_iff] at hze hse hv
        rcases hv with rfl | rfl
        · rcases hze with hza | hzb
          · rw [← hza]; exact hz_lt
          · rcases hse with hsa | hsb
            · rw [← hsa]; exact hs_lt
            · exact absurd (hzb.trans hsb.symm) hzs
        · rcases hze with hza | hzb
          · rcases hse with hsa | hsb
            · exact absurd (hza.trans hsa.symm) hzs
            · rw [← hsb]; exact hs_lt
          · rw [← hzb]; exact hz_lt
      · exact fun v hv => (mem_S_set.mp ((Finset.mem_filter.mp h2).2 v hv)).2
    have := he_lt_r0 o hoe
    omega
  have hE01_S_card : E01_S.card = (w.r₀ - 2) + k11_count w := by
    have hbij_S : ∀ s ∈ S_set w, degS_01 w s = (E01_S.filter fun e => s ∈ e).card := by
      intro s hs
      refine Finset.card_bij (fun z _ => s(z, s)) ?_ ?_ ?_
      · intro z hz
        rcases Finset.mem_filter.mp hz with ⟨hzN, hz2⟩
        rw [SimpleGraph.mem_neighborFinset] at hzN
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hzN.symm,
            ⟨z, (hnot01 z).mpr hz2, Sym2.mem_mk_left z s⟩,
            ⟨s, hs, Sym2.mem_mk_right z s⟩⟩, Sym2.mem_mk_right z s⟩
      · intro z₁ _ z₂ _ h
        rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact h1
        · exact h1.trans h2
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨he01, hse⟩
        rcases Finset.mem_filter.mp he01 with ⟨heG, ⟨z, hzP, hze⟩, _⟩
        obtain ⟨a, b, rfl⟩ := sym2_exists_pair e
        have hadj : w.G'.Adj a b := (w.G'.mem_edgeSet).mp (SimpleGraph.mem_edgeFinset.mp heG)
        have hz2 := (hnot01 z).mp hzP
        have hs2 := (mem_S_set.mp hs).1
        have hz_ne_s : z ≠ s := fun h => by subst h; omega
        simp only [Sym2.mem_iff] at hze hse
        rcases hze with rfl | rfl <;> rcases hse with rfl | rfl
        · exact absurd rfl hz_ne_s
        · exact ⟨z, Finset.mem_filter.mpr ⟨(w.G'.mem_neighborFinset s z).mpr hadj.symm, hz2⟩, rfl⟩
        · exact ⟨z, Finset.mem_filter.mpr ⟨(w.G'.mem_neighborFinset s z).mpr hadj, hz2⟩, Sym2.eq_swap⟩
        · exact absurd rfl hz_ne_s
    have hE_S_uniq : ∀ e ∈ E01_S, ((S_set w).filter fun s => s ∈ e).card = 1 := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨_, ⟨z, hzP, hze⟩, ⟨s, hsS, hse⟩⟩
      obtain ⟨a, b, rfl⟩ := sym2_exists_pair e
      have hz2 := (hnot01 z).mp hzP
      have hzs : z ≠ s := fun h => by
        have hs2 := (mem_S_set.mp hsS).1
        subst h; omega
      have hsub : (S_set w).filter (fun u => u ∈ s(a, b)) ⊆ {s} := by
        intro u hu
        rcases Finset.mem_filter.mp hu with ⟨huS, hue⟩
        have hu2 := (mem_S_set.mp huS).1
        simp only [Sym2.mem_iff] at hze hse hue
        rw [Finset.mem_singleton]
        rcases hze with hza | hzb <;> rcases hse with hsa | hsb
        · exact absurd (hza.trans hsa.symm) hzs
        · rcases hue with hua | hub
          · exfalso; rw [hua, ← hza] at hu2; omega
          · exact hub.trans hsb.symm
        · rcases hue with hua | hub
          · exact hua.trans hsa.symm
          · exfalso; rw [hub, ← hzb] at hu2; omega
        · exact absurd (hzb.trans hsb.symm) hzs
      have hsub1 : ({s} : Finset (Fin w.n')) ⊆ (S_set w).filter (fun u => u ∈ s(a, b)) := by
        intro u hu; rw [Finset.mem_singleton] at hu; subst hu
        exact Finset.mem_filter.mpr ⟨hsS, hse⟩
      exact le_antisymm ((Finset.card_le_card hsub).trans_eq (Finset.card_singleton s))
        ((Finset.card_singleton s).symm.le.trans (Finset.card_le_card hsub1))
    calc E01_S.card
        = ∑ _e ∈ E01_S, 1 := by simp
      _ = ∑ e ∈ E01_S, ((S_set w).filter fun s => s ∈ e).card :=
          (Finset.sum_congr rfl hE_S_uniq).symm
      _ = ∑ e ∈ E01_S, ∑ _s ∈ (S_set w).filter fun s => s ∈ e, 1 :=
          Finset.sum_congr rfl fun _ _ => by simp
      _ = ∑ s ∈ S_set w, ∑ _e ∈ E01_S.filter fun e => s ∈ e, 1 := by
          convert (double_count_bipartite (S_set w) E01_S (fun s e => s ∈ e)).symm
      _ = ∑ s ∈ S_set w, (E01_S.filter fun e => s ∈ e).card :=
          Finset.sum_congr rfl fun _ _ => by simp
      _ = ∑ s ∈ S_set w, degS_01 w s := (Finset.sum_congr rfl hbij_S).symm
      _ = (w.r₀ - 2) + k11_count w := sum_degS_01 w
  rw [hpart, Finset.card_insert_of_notMem hd_seed, Finset.card_union_of_disjoint hd123,
      Finset.card_union_of_disjoint hd12, hE01_S_card]
  have h1 : E_S.card = a_S w := rfl
  have h2 : E_SO.card = b_all w := rfl
  have hr₀ := w.hr₀_ge
  omega

lemma lemma3_budget_eq {Δ T : ℕ} (w : ReducedWitness Δ T) :
    w.C'.card + nonCliqueR0 w + a_S w + s_S Δ w = Δ * (w.r₀ - 2) + 1 := by
  have hsub : w.C' ⊆ edgesMeetR0 w := fun e he =>
    Finset.mem_filter.mpr ⟨(SimpleGraph.mem_edgeFinset).mpr (w.hclique.subset_edges e he),
      w.hall_meet_R₀ e he⟩
  have hsplit : nonCliqueR0 w + w.C'.card = (edgesMeetR0 w).card := by
    unfold nonCliqueR0
    exact Finset.card_sdiff_add_card_eq_card hsub
  have hedg := edgesMeetR0_card_eq w
  have hball := lemma4_b_all_eq w
  have hr₀ := w.hr₀_ge
  rw [Nat.mul_comm (w.r₀ - 2) Δ] at hball
  omega

lemma lemma3_master_budget {Δ T : ℕ} (w : ReducedWitness Δ T) :
    T + nonCliqueR0 w + a_S w + s_S Δ w ≤ Δ * (w.r₀ - 2) + 1 := by
  have hT := w.hclique.card_ge
  have heq := lemma3_budget_eq w
  omega

theorem lemma4_O_bound {Δ T : ℕ} (hΔ : 3 ≤ Δ) (w : ReducedWitness Δ T)
    (hO : (O_set w).Nonempty) :
    ∃ x k : ℕ, 1 ≤ k ∧ k * (O_set w).card ≤ b_all w ∧ x ≤ min (Δ - 2) (a_S w) ∧
      (O_set w).card ≤ (Δ + 1) + (Δ - 3) * (x + k) := by
  have h0_lt : 0 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  have h1_lt : 1 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  let v0 : Fin w.n' := ⟨0, h0_lt⟩
  let v1 : Fin w.n' := ⟨1, h1_lt⟩
  obtain ⟨o₀, ho₀_mem, ho₀_min⟩ :=
    Finset.exists_min_image (O_set w) (degO_S w) hO
  have ho₀_ge : w.r₀ ≤ o₀.1 := (mem_O_set).mp ho₀_mem
  rcases w.houtside_to_S o₀ ho₀_ge with ⟨s₀, hs₀_ge2, hs₀_lt, hs₀o₀_C⟩
  have hs₀_mem : s₀ ∈ S_set w := mem_S_set.mpr ⟨hs₀_ge2, hs₀_lt⟩
  have hs₀o₀_adj : w.G'.Adj s₀ o₀ := (w.G'.mem_edgeSet).mp (w.hclique.subset_edges _ hs₀o₀_C)
  let k : ℕ := degO_S w o₀
  let x : ℕ := (w.G'.neighborFinset s₀ ∩ S_set w).card
  have hk_ge1 : 1 ≤ k := Finset.card_pos.mpr ⟨s₀, Finset.mem_inter.mpr
    ⟨(w.G'.mem_neighborFinset o₀ s₀).mpr hs₀o₀_adj.symm, hs₀_mem⟩⟩
  have hk_mul_O : k * (O_set w).card ≤ b_all w := by
    calc k * (O_set w).card = (O_set w).card * k := Nat.mul_comm _ _
      _ = ∑ _o ∈ O_set w, k := by simp
      _ ≤ ∑ o ∈ O_set w, degO_S w o := Finset.sum_le_sum fun o ho => ho₀_min o ho
      _ = b_all w := sum_degO_S_eq_b_all w
  have hx_le_aS : x ≤ a_S w := by
    let E_S := w.G'.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S_set w
    change (w.G'.neighborFinset s₀ ∩ S_set w).card ≤ E_S.card
    refine Finset.card_le_card_of_injOn (fun s => s(s₀, s)) ?_ ?_
    · intro s hs
      rcases Finset.mem_inter.mp (Finset.mem_coe.mp hs) with ⟨hsN, hsS⟩
      rw [SimpleGraph.mem_neighborFinset] at hsN
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hsN, ?_⟩)
      intro v hv; simp only [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> assumption
    · intro s₁ _ s₂ _ h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact h2
      · exact h2.trans h1
  let y : ℕ := degS_O w s₀
  have hy_ge1 : 1 ≤ y := Finset.card_pos.mpr ⟨o₀, Finset.mem_inter.mpr
    ⟨(w.G'.mem_neighborFinset s₀ o₀).mpr hs₀o₀_adj, ho₀_mem⟩⟩
  have hxy_le : x + y ≤ Δ - 1 := by
    have hhit : ∃ z ∈ ({v0, v1} : Finset (Fin w.n')), z ∈ w.G'.neighborFinset s₀ := by
      rcases w.hR₀_in s₀ hs₀_ge2 hs₀_lt with h0 | h1
      · exact ⟨v0, by simp, (w.G'.mem_neighborFinset s₀ v0).mpr h0.symm⟩
      · exact ⟨v1, by simp, (w.G'.mem_neighborFinset s₀ v1).mpr h1.symm⟩
    rcases hhit with ⟨z, hzP, hzN⟩
    have hdisj_SO : Disjoint (w.G'.neighborFinset s₀ ∩ S_set w) (w.G'.neighborFinset s₀ ∩ O_set w) :=
      Finset.disjoint_left.mpr fun a ha1 ha2 =>
        (Finset.disjoint_left.mp (S_O_disjoint w)) (Finset.mem_inter.mp ha1).2 (Finset.mem_inter.mp ha2).2
    have hsub : (w.G'.neighborFinset s₀ ∩ S_set w) ∪ (w.G'.neighborFinset s₀ ∩ O_set w) ⊆
        (w.G'.neighborFinset s₀).erase z := by
      intro a ha
      refine Finset.mem_erase.mpr ⟨fun hza => ?_, ?_⟩
      · subst hza
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzP
        rcases Finset.mem_union.mp ha with h1 | h1
        · have := (mem_S_set.mp (Finset.mem_inter.mp h1).2).1
          rcases hzP with rfl | rfl <;> simp [v0, v1] at this
        · have := mem_O_set.mp (Finset.mem_inter.mp h1).2
          have := w.hr₀_ge
          rcases hzP with rfl | rfl <;> simp [v0, v1] at this <;> omega
      · rcases Finset.mem_union.mp ha with h1 | h1 <;> exact (Finset.mem_inter.mp h1).1
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj_SO] at hc
    have her := Finset.card_erase_add_one hzN
    have hdeg := w.hmaxDeg s₀
    rw [← w.G'.card_neighborFinset_eq_degree] at hdeg
    have hx_def : x = (w.G'.neighborFinset s₀ ∩ S_set w).card := rfl
    have hy_def : y = (w.G'.neighborFinset s₀ ∩ O_set w).card := rfl
    omega
  have hx_le_D2 : x ≤ Δ - 2 := by omega
  let wO : ℕ := (w.G'.neighborFinset o₀ ∩ O_set w).card
  have hwO_le : wO ≤ Δ - k := by
    have hdisj : Disjoint (w.G'.neighborFinset o₀ ∩ S_set w) (w.G'.neighborFinset o₀ ∩ O_set w) :=
      Finset.disjoint_left.mpr fun a ha1 ha2 =>
        (Finset.disjoint_left.mp (S_O_disjoint w)) (Finset.mem_inter.mp ha1).2 (Finset.mem_inter.mp ha2).2
    have hsub : (w.G'.neighborFinset o₀ ∩ S_set w) ∪ (w.G'.neighborFinset o₀ ∩ O_set w) ⊆
        w.G'.neighborFinset o₀ := fun _ ha => by
      rcases Finset.mem_union.mp ha with h | h <;> exact (Finset.mem_inter.mp h).1
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at hc
    have hdeg := w.hmaxDeg o₀
    rw [← w.G'.card_neighborFinset_eq_degree] at hdeg
    have hk_def : k = (w.G'.neighborFinset o₀ ∩ S_set w).card := rfl
    omega
  let O_near : Finset (Fin w.n') :=
    (w.G'.neighborFinset s₀ ∩ O_set w) ∪ (w.G'.neighborFinset o₀ ∩ O_set w)
  have hO_near_sub : O_near ⊆ O_set w := fun _ ho => by
    rcases Finset.mem_union.mp ho with h | h <;> exact (Finset.mem_inter.mp h).2
  have ho₀_near : o₀ ∈ O_near :=
    Finset.mem_union_left _ (Finset.mem_inter.mpr
      ⟨(w.G'.mem_neighborFinset s₀ o₀).mpr hs₀o₀_adj, ho₀_mem⟩)
  have hO_near_card : O_near.card ≤ y + wO := Finset.card_union_le _ _
  let S_1 : Finset (Fin w.n') :=
    (w.G'.neighborFinset s₀ ∩ S_set w) ∪ ((w.G'.neighborFinset o₀ ∩ S_set w).erase s₀)
  have hS1_card : S_1.card ≤ x + (k - 1) := by
    have hs₀_in : s₀ ∈ w.G'.neighborFinset o₀ ∩ S_set w :=
      Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset o₀ s₀).mpr hs₀o₀_adj.symm, hs₀_mem⟩
    have her : ((w.G'.neighborFinset o₀ ∩ S_set w).erase s₀).card + 1 =
        (w.G'.neighborFinset o₀ ∩ S_set w).card := Finset.card_erase_add_one hs₀_in
    have hu : S_1.card ≤ (w.G'.neighborFinset s₀ ∩ S_set w).card +
        ((w.G'.neighborFinset o₀ ∩ S_set w).erase s₀).card := Finset.card_union_le _ _
    have hk_def : k = (w.G'.neighborFinset o₀ ∩ S_set w).card := rfl
    omega
  have hS1_sub : S_1 ⊆ S_set w := fun s hs => by
    rcases Finset.mem_union.mp hs with h | h
    · exact (Finset.mem_inter.mp h).2
    · exact (Finset.mem_inter.mp (Finset.mem_erase.mp h).2).2
  have hfar_sub : O_set w \ O_near ⊆ S_1.biUnion fun s => w.G'.neighborFinset s ∩ (O_set w \ O_near) := by
    intro o ho
    rcases Finset.mem_sdiff.mp ho with ⟨hoO, hoN⟩
    have ho_ge := mem_O_set.mp hoO
    rcases w.houtside_to_S o ho_ge with ⟨s, hs2, hslt, hso_C⟩
    have hs_adj_o : w.G'.Adj s o := (w.G'.mem_edgeSet).mp (w.hclique.subset_edges _ hso_C)
    have hs_mem : s ∈ S_set w := mem_S_set.mpr ⟨hs2, hslt⟩
    have ho_ne_o0 : o ≠ o₀ := fun h => hoN (h ▸ ho₀_near)
    have hnot_s0o : ¬ w.G'.Adj s₀ o := fun h =>
      hoN (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset s₀ o).mpr h, hoO⟩))
    have hnot_o0o : ¬ w.G'.Adj o₀ o := fun h =>
      hoN (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset o₀ o).mpr h, hoO⟩))
    rcases w.hclique.pairwise_strong _ hso_C _ hs₀o₀_C with ⟨a, b, ha, hb, hab⟩
    simp only [Sym2.mem_iff] at ha hb
    have hs_in_S1 : s ∈ S_1 := by
      have hs_ne_s0 : s ≠ s₀ := fun h => hnot_s0o (h ▸ hs_adj_o)
      rcases ha with ha_s | ha_o <;> rcases hb with hb_s0 | hb_o0
      · rw [ha_s, hb_s0] at hab
        rcases hab with h_eq | h_adj
        · exact absurd h_eq hs_ne_s0
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
            ⟨(w.G'.mem_neighborFinset s₀ s).mpr h_adj.symm, hs_mem⟩)
      · rw [ha_s, hb_o0] at hab
        rcases hab with h_eq | h_adj
        · exact absurd h_eq (fun h => (Finset.disjoint_left.mp (S_O_disjoint w)) hs_mem (h ▸ ho₀_mem))
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hs_ne_s0,
            Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset o₀ s).mpr h_adj.symm, hs_mem⟩⟩)
      · rw [ha_o, hb_s0] at hab
        rcases hab with h_eq | h_adj
        · exact absurd h_eq (fun h => (Finset.disjoint_left.mp (S_O_disjoint w)) (h ▸ hs₀_mem) hoO)
        · exact absurd h_adj.symm hnot_s0o
      · rw [ha_o, hb_o0] at hab
        rcases hab with h_eq | h_adj
        · exact absurd h_eq ho_ne_o0
        · exact absurd h_adj.symm hnot_o0o
    exact Finset.mem_biUnion.mpr ⟨s, hs_in_S1, Finset.mem_inter.mpr
      ⟨(w.G'.mem_neighborFinset s o).mpr hs_adj_o, Finset.mem_sdiff.mpr ⟨hoO, hoN⟩⟩⟩
  have hfar_card : (O_set w \ O_near).card ≤ (Δ - 2) * S_1.card := by
    calc (O_set w \ O_near).card
        ≤ (S_1.biUnion fun s => w.G'.neighborFinset s ∩ (O_set w \ O_near)).card :=
          Finset.card_le_card hfar_sub
      _ ≤ ∑ s ∈ S_1, (w.G'.neighborFinset s ∩ (O_set w \ O_near)).card := Finset.card_biUnion_le
      _ ≤ ∑ _s ∈ S_1, (Δ - 2) := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hs_mem := hS1_sub hs
          obtain ⟨hs2, hslt⟩ := mem_S_set.mp hs_mem
          have hhit01 : ∃ z ∈ ({v0, v1} : Finset (Fin w.n')), z ∈ w.G'.neighborFinset s := by
            rcases w.hR₀_in s hs2 hslt with h0 | h1
            · exact ⟨v0, by simp, (w.G'.mem_neighborFinset s v0).mpr h0.symm⟩
            · exact ⟨v1, by simp, (w.G'.mem_neighborFinset s v1).mpr h1.symm⟩
          have hhit_so : ∃ u ∈ ({s₀, o₀} : Finset (Fin w.n')), u ∈ w.G'.neighborFinset s := by
            rcases Finset.mem_union.mp hs with hs_a | hs_b
            · exact ⟨s₀, by simp, (w.G'.mem_neighborFinset s s₀).mpr
                ((w.G'.mem_neighborFinset s₀ s).mp (Finset.mem_inter.mp hs_a).1).symm⟩
            · exact ⟨o₀, by simp, (w.G'.mem_neighborFinset s o₀).mpr
                ((w.G'.mem_neighborFinset o₀ s).mp (Finset.mem_inter.mp (Finset.mem_erase.mp hs_b).2).1).symm⟩
          rcases hhit01 with ⟨z, hzP, hzN⟩
          rcases hhit_so with ⟨u, huQ, huN⟩
          have hz_ne_u : z ≠ u := by
            intro h; subst h
            have hz2 : z.1 < 2 := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hzP
              rcases hzP with rfl | rfl <;> simp [v0, v1]
            have hzge2 : 2 ≤ z.1 := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at huQ
              have := w.hr₀_ge
              rcases huQ with rfl | rfl <;> omega
            omega
          have hsub_s : w.G'.neighborFinset s ∩ (O_set w \ O_near) ⊆
              (w.G'.neighborFinset s) \ {z, u} := by
            intro v hv
            rcases Finset.mem_inter.mp hv with ⟨hvN, hv_diff⟩
            rcases Finset.mem_sdiff.mp hv_diff with ⟨hvO, hvNotNear⟩
            refine Finset.mem_sdiff.mpr ⟨hvN, fun hv_zu => ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv_zu
            rcases hv_zu with rfl | rfl
            · have hv_ge := mem_O_set.mp hvO
              have := w.hr₀_ge
              simp only [Finset.mem_insert, Finset.mem_singleton] at hzP
              rcases hzP with rfl | rfl <;> simp [v0, v1] at hv_ge <;> omega
            · simp only [Finset.mem_insert, Finset.mem_singleton] at huQ
              rcases huQ with rfl | rfl
              · exact (Finset.disjoint_left.mp (S_O_disjoint w)) hs₀_mem hvO
              · exact hvNotNear ho₀_near
          have hzu_sub : ({z, u} : Finset (Fin w.n')) ⊆ w.G'.neighborFinset s :=
            Finset.insert_subset_iff.mpr ⟨hzN, Finset.singleton_subset_iff.mpr huN⟩
          have hcard_sdiff := Finset.card_sdiff_of_subset hzu_sub
          rw [Finset.card_pair hz_ne_u, w.G'.card_neighborFinset_eq_degree] at hcard_sdiff
          have hle := Finset.card_le_card hsub_s
          have hdeg := w.hmaxDeg s
          omega
      _ = (Δ - 2) * S_1.card := by simp [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hO_split : (O_set w).card = O_near.card + (O_set w \ O_near).card := by
    have hs := Finset.card_sdiff_add_card_eq_card hO_near_sub
    omega
  have hS1_mul : (Δ - 2) * S_1.card ≤ (Δ - 2) * (x + (k - 1)) := Nat.mul_le_mul_left (Δ - 2) hS1_card
  have hbound : (O_set w).card ≤ (Δ + 1) + (Δ - 3) * (x + k) := by
    have hΔ1 : 1 ≤ Δ := by omega
    have hΔ2 : 2 ≤ Δ := by omega
    have hk_le : k ≤ Δ := by
      have hk_deg : k ≤ w.G'.degree o₀ := by
        rw [← w.G'.card_neighborFinset_eq_degree]
        exact Finset.card_le_card Finset.inter_subset_left
      exact hk_deg.trans (w.hmaxDeg o₀)
    have h1 : O_near.card ≤ (Δ - 1 - x) + (Δ - k) := by omega
    have h2 : (O_set w \ O_near).card ≤ (Δ - 2) * (x + k - 1) := by
      calc (O_set w \ O_near).card ≤ (Δ - 2) * S_1.card := hfar_card
        _ ≤ (Δ - 2) * (x + (k - 1)) := Nat.mul_le_mul_left (Δ - 2) hS1_card
        _ = (Δ - 2) * (x + k - 1) := by congr 1; omega
    have hsum_nat : (O_set w).card ≤ (Δ - 1 - x) + (Δ - k) + (Δ - 2) * (x + k - 1) := by omega
    have hx_le1 : x ≤ Δ - 1 := by omega
    have hxk1 : 1 ≤ x + k := by omega
    have hid : ((Δ - 1 - x) + (Δ - k) + (Δ - 2) * (x + k - 1) : ℕ) =
        (Δ + 1) + (Δ - 3) * (x + k) := by
      zify [hΔ, hΔ1, hΔ2, hk_ge1, hk_le, hx_le1, hxk1]
      ring
    omega
  exact ⟨x, k, hk_ge1, hk_mul_O, le_min hx_le_D2 hx_le_aS, hbound⟩

end

end D6
