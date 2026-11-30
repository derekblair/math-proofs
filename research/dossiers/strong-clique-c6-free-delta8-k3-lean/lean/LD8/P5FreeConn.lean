/-
  `LD8/P5FreeConn.lean`: Connected `P₄`-free and `P₅`-free edge bounds (`PROOF_1C_D8.md` §2.1, Lemma C1):
  `IsP4Free`, `IsP5Free`, `conn_p4free_edges_le_pred`, `conn_p5free_edges_le_card`.
  Uses direct walk induction (`CRITIQUE_1C.md` `MINOR-4`).
-/

import LD3.Defs
import LD3.TutteBergeEasy
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Card

namespace LD8

open scoped Classical
open SimpleGraph LD3

/-- A simple graph is `P₄`-free if it contains no 4-vertex simple path. -/
def IsP4Free {W : Type*} (K : SimpleGraph W) : Prop :=
  ¬ ∃ u₀ u₁ u₂ u₃ : W, [u₀, u₁, u₂, u₃].Nodup ∧
    K.Adj u₀ u₁ ∧ K.Adj u₁ u₂ ∧ K.Adj u₂ u₃

/-- A simple graph is `P₅`-free if it contains no 5-vertex simple path. -/
def IsP5Free {W : Type*} (K : SimpleGraph W) : Prop :=
  ¬ ∃ u₀ u₁ u₂ u₃ u₄ : W, [u₀, u₁, u₂, u₃, u₄].Nodup ∧
    K.Adj u₀ u₁ ∧ K.Adj u₁ u₂ ∧ K.Adj u₂ u₃ ∧ K.Adj u₃ u₄

private lemma false_of_p4 {W : Type*} {K : SimpleGraph W} (hP4 : IsP4Free K)
    (u₀ u₁ u₂ u₃ : W)
    (h01 : u₀ ≠ u₁) (h02 : u₀ ≠ u₂) (h03 : u₀ ≠ u₃)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (e01 : K.Adj u₀ u₁) (e12 : K.Adj u₁ u₂) (e23 : K.Adj u₂ u₃) : False := by
  apply hP4
  refine ⟨u₀, u₁, u₂, u₃, ?_, e01, e12, e23⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true]
  exact ⟨⟨h01, h02, h03⟩, ⟨h12, h13⟩, h23⟩

private lemma false_of_p5 {W : Type*} {K : SimpleGraph W} (hP5 : IsP5Free K)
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

private lemma exists_adj_crossing {W : Type*} {K : SimpleGraph W} (hconn : K.Preconnected)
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

private lemma walk_first_hit_pair {W : Type*} {K : SimpleGraph W} {x y : W}
    {a b : W} (p : K.Walk a b) (ha : a ∉ ({x, y} : Finset W)) (hb : b ∈ ({x, y} : Finset W)) :
    (∃ r ∈ ({x, y} : Finset W), K.Adj a r) ∨
    (∃ p₂ p₁ r : W, p₂ ∉ ({x, y} : Finset W) ∧ p₁ ∉ ({x, y} : Finset W) ∧
      r ∈ ({x, y} : Finset W) ∧ K.Adj p₂ p₁ ∧ K.Adj p₁ r) := by
  induction p with
  | nil => exact absurd hb ha
  | @cons a c b hadj q ih =>
    by_cases hc : c ∈ ({x, y} : Finset W)
    · exact Or.inl ⟨c, hc, hadj⟩
    · rcases ih hc hb with ⟨r, hr, hcr⟩ | hrest
      · exact Or.inr ⟨a, c, r, ha, hc, hr, hadj, hcr⟩
      · exact Or.inr hrest

private lemma exists_notMem_of_card_lt {W : Type*} [Fintype W] {s : Finset W}
    (hs : s.card < Fintype.card W) : ∃ x : W, x ∉ s := by
  by_contra h
  push Not at h
  have hu : s = Finset.univ := Finset.eq_univ_iff_forall.mpr h
  rw [hu, Finset.card_univ] at hs
  omega

/-- Connected `P₄`-free graph on `m ≥ 5` vertices has at most `m - 1` edges (it is a star). -/
lemma conn_p4free_edges_le_pred {W : Type*} [Fintype W] {K : SimpleGraph W}
    (hconn : K.Connected) (hP4 : IsP4Free K) (hm : 5 ≤ Fintype.card W) :
    K.edgeFinset.card ≤ Fintype.card W - 1 := by
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u₀⟩ := hconn.nonempty
  obtain ⟨v₀, huv₀⟩ := hconn.preconnected.exists_adj_of_nontrivial u₀
  have hne0 : u₀ ≠ v₀ := K.ne_of_adj huv₀
  have hS2_card : ({u₀, v₀} : Finset W).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hne0]), Finset.card_singleton]
  obtain ⟨z₂, hz₂⟩ := exists_notMem_of_card_lt (by rw [hS2_card]; omega : ({u₀, v₀} : Finset W).card < Fintype.card W)
  obtain ⟨a₂, ha₂, w, hw_not, hadj₂⟩ :=
    exists_adj_crossing hconn.preconnected {u₀, v₀} (Finset.mem_insert_self u₀ {v₀}) hz₂
  have hw_u0 : w ≠ u₀ := fun h => hw_not (by simp [h])
  have hw_v0 : w ≠ v₀ := fun h => hw_not (by simp [h])
  have hP3 : ∃ u v w : W, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ K.Adj v u ∧ K.Adj u w := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha₂
    rcases ha₂ with ha2_u | ha2_v
    · rw [ha2_u] at hadj₂
      exact ⟨u₀, v₀, w, hne0, hw_u0.symm, hw_v0.symm, huv₀.symm, hadj₂⟩
    · rw [ha2_v] at hadj₂
      exact ⟨v₀, u₀, w, hne0.symm, hw_v0.symm, hw_u0.symm, huv₀, hadj₂⟩
  obtain ⟨u, v, w, huv, huw, hvw, hvu, huw_adj⟩ := hP3
  have hnot_vw : ¬ K.Adj v w := by
    intro hvw_adj
    have hS3_card : ({u, v, w} : Finset W).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [huv, huw]),
        Finset.card_insert_of_notMem (by simp [hvw]), Finset.card_singleton]
    obtain ⟨z₀, hz₀⟩ := exists_notMem_of_card_lt (by rw [hS3_card]; omega : ({u, v, w} : Finset W).card < Fintype.card W)
    obtain ⟨p, hp, z, hz_not, hpz⟩ :=
      exists_adj_crossing hconn.preconnected {u, v, w} (Finset.mem_insert_self u {v, w}) hz₀
    have hzu : z ≠ u := fun h => hz_not (by simp [h])
    have hzv : z ≠ v := fun h => hz_not (by simp [h])
    have hzw : z ≠ w := fun h => hz_not (by simp [h])
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with hpu | hpv | hpw
    · rw [hpu] at hpz
      exact false_of_p4 hP4 z u v w hzu hzv hzw huv huw hvw hpz.symm hvu.symm hvw_adj
    · rw [hpv] at hpz
      exact false_of_p4 hP4 z v u w hzv hzu hzw huv.symm hvw huw hpz.symm hvu huw_adj
    · rw [hpw] at hpz
      exact false_of_p4 hP4 z w u v hzw hzu hzv huw.symm hvw.symm huv hpz.symm huw_adj.symm hvu.symm
  have h_vw_other : ∀ a b : W, K.Adj a b → a ≠ u → b ≠ u →
      (a = v ∨ a = w) → b ≠ v → b ≠ w → False := by
    intro a b hab _ hbu ha_vw hbv hbw
    rcases ha_vw with hav | haw
    · rw [hav] at hab
      exact false_of_p4 hP4 b v u w hbv hbu hbw huv.symm hvw huw hab.symm hvu huw_adj
    · rw [haw] at hab
      exact false_of_p4 hP4 b w u v hbw hbu hbv huw.symm hvw.symm huv hab.symm huw_adj.symm hvu.symm
  have hinc_u : ∀ x y : W, K.Adj x y → x = u ∨ y = u := by
    intro x y hxy
    by_contra hnu
    push Not at hnu
    obtain ⟨hx_u, hy_u⟩ := hnu
    have hxy_ne : x ≠ y := K.ne_of_adj hxy
    by_cases hx_vw : x = v ∨ x = w <;> by_cases hy_vw : y = v ∨ y = w
    · rcases hx_vw with rfl | rfl <;> rcases hy_vw with rfl | rfl
      · exact absurd rfl hxy_ne
      · exact hnot_vw hxy
      · exact hnot_vw hxy.symm
      · exact absurd rfl hxy_ne
    · simp only [not_or] at hy_vw
      exact h_vw_other x y hxy hx_u hy_u hx_vw hy_vw.1 hy_vw.2
    · simp only [not_or] at hx_vw
      exact h_vw_other y x hxy.symm hy_u hx_u hy_vw hx_vw.1 hx_vw.2
    · simp only [not_or] at hx_vw hy_vw
      have hu_not : u ∉ ({x, y} : Finset W) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨Ne.symm hx_u, Ne.symm hy_u⟩
      have hy'_ex : ∀ r ∈ ({x, y} : Finset W),
          ∃ y' ∈ ({x, y} : Finset W), y' ≠ r ∧ K.Adj r y' := by
        intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with hr_x | hr_y
        · rw [hr_x]; exact ⟨y, Finset.mem_insert_of_mem (Finset.mem_singleton_self y), hxy_ne.symm, hxy⟩
        · rw [hr_y]; exact ⟨x, Finset.mem_insert_self x {y}, hxy_ne, hxy.symm⟩
      have hne_w : ∀ z ∈ ({x, y} : Finset W), z ≠ w := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> [exact hx_vw.2; exact hy_vw.2]
      obtain ⟨p⟩ := hconn.preconnected u x
      rcases walk_first_hit_pair p hu_not (Finset.mem_insert_self x {y}) with
        ⟨r, hr, hur⟩ | ⟨p₂, p₁, r, hp2_not, hp1_not, hr, h21, h1r⟩
      · obtain ⟨y', hy'_mem, hy'_ne, hry'⟩ := hy'_ex r hr
        have hru : r ≠ u := (K.ne_of_adj hur).symm
        have hy'u : y' ≠ u := fun h => hu_not (h ▸ hy'_mem)
        exact false_of_p4 hP4 w u r y' huw.symm (hne_w r hr).symm (hne_w y' hy'_mem).symm
          hru.symm hy'u.symm hy'_ne.symm huw_adj.symm hur hry'
      · obtain ⟨y', hy'_mem, hy'_ne, hry'⟩ := hy'_ex r hr
        exact false_of_p4 hP4 p₂ p₁ r y' (K.ne_of_adj h21) (fun h => hp2_not (h ▸ hr))
          (fun h => hp2_not (h ▸ hy'_mem)) (K.ne_of_adj h1r)
          (fun h => hp1_not (h ▸ hy'_mem)) hy'_ne.symm h21 h1r hry'
  have hsub : K.edgeFinset ⊆ (K.neighborFinset u).image fun x => s(u, x) := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : K.Adj x y := K.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)
      rcases hinc_u x y hadj with rfl | rfl
      · exact Finset.mem_image.mpr ⟨y, (K.mem_neighborFinset x y).mpr hadj, rfl⟩
      · exact Finset.mem_image.mpr ⟨x, (K.mem_neighborFinset y x).mpr hadj.symm, Sym2.eq_swap⟩
  have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [SimpleGraph.card_neighborFinset_eq_degree] at hle
  have hlt := K.degree_lt_card_verts u
  omega

/-- **Lemma C1 (`PROOF_1C_D8.md` §2.1):** Connected `P₅`-free graph on `m ≥ 5` vertices
    has at most `m` edges. -/
theorem conn_p5free_edges_le_card {W : Type*} [Fintype W] {K : SimpleGraph W}
    (hconn : K.Connected) (hP5 : IsP5Free K) (hm : 5 ≤ Fintype.card W) :
    K.edgeFinset.card ≤ Fintype.card W := by
  by_cases hP4 : IsP4Free K
  · exact (conn_p4free_edges_le_pred hconn hP4 hm).trans (Nat.sub_le _ _)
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
      exact false_of_p5 hP5 z a b c d hza' hzb' hzc' hzd' hab_ne hac_ne had_ne hbc_ne hbd_ne hcd_ne
        hza hab hbc hcd
    have hz_nd : ∀ z ∈ Z, ¬ K.Adj z d := fun z hz hzd => by
      obtain ⟨hza', hzb', hzc', hzd'⟩ := hz_ne z hz
      exact false_of_p5 hP5 a b c d z hab_ne hac_ne had_ne (Ne.symm hza') hbc_ne hbd_ne (Ne.symm hzb')
        hcd_ne (Ne.symm hzc') (Ne.symm hzd') hab hbc hcd hzd.symm
    have hz_nbc : ∀ z ∈ Z, ¬ (K.Adj z b ∧ K.Adj z c) := fun z hz ⟨hzb, hzc⟩ => by
      obtain ⟨hza', hzb', hzc', hzd'⟩ := hz_ne z hz
      exact false_of_p5 hP5 a b z c d hab_ne (Ne.symm hza') hac_ne had_ne (Ne.symm hzb') hbc_ne hbd_ne
        hzc' hzd' hcd_ne hab hzb.symm hzc hcd
    have hz1_Z : ∀ z ∈ Z₁, ∀ z' ∈ Z, ¬ K.Adj z z' := fun z hz z' hz' hzz' => by
      have hne : z ≠ z' := K.ne_of_adj hzz'
      have hzZ : z ∈ Z := (Finset.mem_filter.mp hz).1
      obtain ⟨hza, hzb, hzc, hzd⟩ := hz_ne z hzZ
      obtain ⟨hz'a, hz'b, hz'c, hz'd⟩ := hz_ne z' hz'
      rcases (Finset.mem_filter.mp hz).2 with hzb_adj | hzc_adj
      · exact false_of_p5 hP5 z' z b c d (Ne.symm hne) hz'b hz'c hz'd hzb hzc hzd hbc_ne hbd_ne hcd_ne
          hzz'.symm hzb_adj hbc hcd
      · exact false_of_p5 hP5 a b c z z' hab_ne hac_ne (Ne.symm hza) (Ne.symm hz'a)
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
      obtain ⟨p, hpA, q, hqA, hpq⟩ := exists_adj_crossing hconn.preconnected A haA hz₀A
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
    obtain ⟨z₀, hz₀Z⟩ := Finset.card_pos.mp (by omega : 0 < Z.card)
    obtain ⟨hz₀a, hz₀b, hz₀c, hz₀d⟩ := hz_ne z₀ hz₀Z
    have hz₀Z1 : z₀ ∈ Z₁ := hZ_eq_Z1 ▸ hz₀Z
    have hES0_le : E_S0.card ≤ 4 := by
      have hall6 : ∀ e ∈ E_S0,
          e ∈ ({s(a, b), s(b, c), s(c, d), s(a, c), s(b, d), s(a, d)} : Finset (Sym2 W)) := by
        intro e he
        obtain ⟨heK, heS⟩ := Finset.mem_filter.mp he
        induction e using Sym2.ind with
        | _ x y =>
          have hne : x ≠ y := K.ne_of_adj (K.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp heK))
          have hx := heS x (Sym2.mem_mk_left x y)
          have hy := heS y (Sym2.mem_mk_right x y)
          simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
            first | exact absurd rfl hne | simp [Sym2.eq_swap]
      have hcard4 : ∀ (p₁ : Sym2 W),
          (∀ e ∈ E_S0, e ∈ ({s(a, b), s(b, c), s(c, d), p₁} : Finset (Sym2 W))) →
          E_S0.card ≤ 4 := fun p₁ hsub =>
        (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
          (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
            (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp))))))
      have hnot_mem : ∀ u v : W, ¬ K.Adj u v → s(u, v) ∉ E_S0 := fun u v hnuv hmem =>
        hnuv (K.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp hmem).1))
      rcases (Finset.mem_filter.mp hz₀Z1).2 with hz₀_b | hz₀_c
      · have had : s(a, d) ∉ E_S0 := hnot_mem a d fun hadj =>
          false_of_p5 hP5 z₀ b a d c hz₀b hz₀a hz₀d hz₀c (Ne.symm hab_ne)
            hbd_ne hbc_ne had_ne hac_ne (Ne.symm hcd_ne) hz₀_b hab.symm hadj hcd.symm
        have hac : s(a, c) ∉ E_S0 := hnot_mem a c fun hadj =>
          false_of_p5 hP5 z₀ b a c d hz₀b hz₀a hz₀c hz₀d (Ne.symm hab_ne)
            hbc_ne hbd_ne hac_ne had_ne hcd_ne hz₀_b hab.symm hadj hcd
        refine hcard4 s(b, d) fun e he => ?_
        have h6 := hall6 e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at h6 ⊢
        rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact absurd he hac
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact absurd he had
      · have had : s(a, d) ∉ E_S0 := hnot_mem a d fun hadj =>
          false_of_p5 hP5 z₀ c d a b hz₀c hz₀d hz₀a hz₀b hcd_ne
            (Ne.symm hac_ne) (Ne.symm hbc_ne) (Ne.symm had_ne) (Ne.symm hbd_ne) hab_ne
            hz₀_c hcd hadj.symm hab
        have hbd : s(b, d) ∉ E_S0 := hnot_mem b d fun hadj =>
          false_of_p5 hP5 z₀ c d b a hz₀c hz₀d hz₀b hz₀a hcd_ne
            (Ne.symm hbc_ne) (Ne.symm hac_ne) (Ne.symm hbd_ne) (Ne.symm had_ne) (Ne.symm hab_ne)
            hz₀_c hcd hadj.symm hab.symm
        refine hcard4 s(a, c) fun e he => ?_
        have h6 := hall6 e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at h6 ⊢
        rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact absurd he hbd
        · exact absurd he had
    have hsum_le : K.edgeFinset.card ≤ E_S0.card + E_Z.card :=
      (Finset.card_le_card hE_cov).trans (Finset.card_union_le E_S0 E_Z)
    omega


end LD8
