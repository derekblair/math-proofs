module

public import K4D10F.Ext
public import K4D10M.Class15

/-!
K4D10F.Cell51 — cell (5,1) at Δ = 10 (PROOF §C; native, Neon review pending).
A violation gives n_x ≥ 7 on U (erase accounting) and e(G[U]) ≤ 3; some 4-subset S = U − v spans ≤ 1 edge, so S carries
a cyclic 4-tuple of non-edges, and the sharp lemma closes a C8.
-/

@[expose] public section
namespace K4D10F
open SimpleGraph KGen K4D10M K4D10G.Cell43

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_card_filter_mem2 {V : Type*} [DecidableEq V]
    (E : Finset (Sym2 V)) (S : Finset V) :
    ∑ e ∈ E, (S.filter (fun x => x ∈ e)).card =
    ∑ x ∈ S, (E.filter (fun e => x ∈ e)).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

private lemma card_filter_mem_edgeFinset_le_degree2 {V : Type*} [Fintype V] [DecidableEq V]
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

private lemma card_filter_U_add_inducedEdges_le2 {V : Type*} [Fintype V] [DecidableEq V]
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
    rw [sum_card_filter_mem2]
    calc ∑ x ∈ U, (E_G.filter (fun e => x ∈ e)).card
        ≤ ∑ x ∈ U, G.degree x :=
          Finset.sum_le_sum fun x _ =>
            card_filter_mem_edgeFinset_le_degree2 G E_G (Finset.filter_subset _ _) x
      _ ≤ ∑ _x ∈ U, Δ := Finset.sum_le_sum fun x hx => hΔ x hx
      _ = U.card * Δ := by simp
  have hleC := Finset.card_le_card hsubC
  change (C.filter (fun e => ∃ v ∈ e, v ∈ U)).card + E_in.card ≤ U.card * Δ
  omega

/-- a cyclic 4-tuple of non-adjacent vertices of `U` with `n ≥ 6` close a C8 -/
theorem c4_cyc (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (U : Finset V) (x : Fin 4 → V) (hx : ∀ i, x i ∈ U)
    (hinj : Function.Injective x) (h01 : ¬ G.Adj (x 0) (x 1)) (h12 : ¬ G.Adj (x 1) (x 2))
    (h23 : ¬ G.Adj (x 2) (x 3)) (h30 : ¬ G.Adj (x 3) (x 0)) (hn : ∀ i, 6 ≤ (extNbrs C U (x i)).card) :
    False := by
  classical
  have hsc := sc_of G C hC
  have hfree := free_of G hC8
  set W := Finset.univ \ U with hW
  have hX : ∀ i, ∀ w ∈ extNbrs C U (x i), (edgeInducedGraph G C hC.1).Adj (x i) w ∧ w ∈ W := fun i w hw => by
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hw
    exact ⟨h2, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, h1⟩⟩
  have hcn : ∀ i j, i ≠ j → ¬ G.Adj (x i) (x j) → 4 ≤ (CN G W (x i) (x j)).card := fun i j hij hna => by
    rcases sl_cn G (edgeInducedGraph G C hC.1) hsc W (x i) (x j) (hinj.ne hij) hna _ _ (hX i) (hX j) hfree
      with h | h
    · have := hn i; omega
    · have := hn j; omega
  have hc : ∀ i j, ∀ r ∈ CN G W (x i) (x j), G.Adj (x i) r ∧ G.Adj (x j) r ∧ r ∉ U := fun i j r hr => by
    obtain ⟨h1, h2, h3⟩ := (mem_CN G).1 hr
    exact ⟨h2, h3, (Finset.mem_sdiff.1 h1).2⟩
  have c01 := hcn 0 1 (by decide) h01; have c12 := hcn 1 2 (by decide) h12
  have c23 := hcn 2 3 (by decide) h23; have c30 := hcn 3 0 (by decide) h30
  obtain ⟨r1, hr1⟩ := Finset.card_pos.1 (by omega : 0 < (CN G W (x 0) (x 1)).card)
  obtain ⟨r2, hr2, hr21⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {r1}) (t := CN G W (x 1) (x 2)) (by rw [Finset.card_singleton]; omega)
  obtain ⟨r3, hr3, hr3n⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {r1, r2}) (t := CN G W (x 2) (x 3)) (lt_of_le_of_lt Finset.card_le_two (by omega))
  obtain ⟨r4, hr4, hr4n⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {r1, r2, r3}) (t := CN G W (x 3) (x 0)) (lt_of_le_of_lt Finset.card_le_three (by omega))
  obtain ⟨a1, b1, u1⟩ := hc 0 1 r1 hr1
  obtain ⟨a2, b2, u2⟩ := hc 1 2 r2 hr2
  obtain ⟨a3, b3, u3⟩ := hc 2 3 r3 hr3
  obtain ⟨a4, b4, u4⟩ := hc 3 0 r4 hr4
  simp only [Finset.mem_singleton, Finset.mem_insert, not_or] at hr21 hr3n hr4n
  obtain ⟨hr31, hr32⟩ := hr3n
  obtain ⟨hr41, hr42, hr43⟩ := hr4n
  have e : ∀ {r : V} (i : Fin 4), r ∉ U → r ≠ x i := fun i hr h => hr (h ▸ hx i)
  have := e 0 u1; have := e 1 u1; have := e 2 u1; have := e 3 u1
  have := e 0 u2; have := e 1 u2; have := e 2 u2; have := e 3 u2
  have := e 0 u3; have := e 1 u3; have := e 2 u3; have := e 3 u3
  have := e 0 u4; have := e 1 u4; have := e 2 u4; have := e 3 u4
  have d01 : x 0 ≠ x 1 := hinj.ne (by decide); have d02 : x 0 ≠ x 2 := hinj.ne (by decide)
  have d03 : x 0 ≠ x 3 := hinj.ne (by decide); have d12 : x 1 ≠ x 2 := hinj.ne (by decide)
  have d13 : x 1 ≠ x 3 := hinj.ne (by decide); have d23 : x 2 ≠ x 3 := hinj.ne (by decide)
  refine hfree (c8_list G (x 0) r1 (x 1) r2 (x 2) r3 (x 3) r4 ?_ a1 b1.symm a2 b2.symm a3 b3.symm a4 b4.symm)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
  repeat' apply And.intro
  all_goals first | assumption | exact Ne.symm ‹_› | exact not_false


theorem mem_ind (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {p q : V} (hp : p ∈ S) (hq : q ∈ S)
    (h : G.Adj p q) : s(p, q) ∈ inducedEdges G S :=
  Finset.mem_filter.2 ⟨G.mem_edgeFinset.2 h, fun v hv => by rcases Sym2.mem_iff.1 hv with rfl | rfl <;> assumption⟩

theorem meet_split (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet)
    (U : Finset V) (x : V) :
    (C.filter fun e => ∃ v ∈ e, v ∈ U).card ≤ (C.filter fun e => ∃ v ∈ e, v ∈ U.erase x).card +
      (extNbrs C U x).card := by
  refine (Finset.card_le_card (t := (C.filter fun e => ∃ v ∈ e, v ∈ U.erase x) ∪
    (extNbrs C U x).image fun w => s(x, w)) fun e he => ?_).trans (Finset.card_union_le _ _ |>.trans
      (Nat.add_le_add_left Finset.card_image_le _))
  obtain ⟨heC, hm⟩ := Finset.mem_filter.1 he
  by_cases h : ∃ v ∈ e, v ∈ U.erase x
  · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨heC, h⟩)
  induction e using Sym2.ind with
  | _ a b =>
    have ha : ¬ (a ≠ x ∧ a ∈ U) := fun h' => h ⟨a, Sym2.mem_mk_left a b, Finset.mem_erase.2 h'⟩
    have hb : ¬ (b ≠ x ∧ b ∈ U) := fun h' => h ⟨b, Sym2.mem_mk_right a b, Finset.mem_erase.2 h'⟩
    have hab : a ≠ b := G.ne_of_adj (G.mem_edgeSet.1 (hC _ heC))
    obtain ⟨v, hv, hvU⟩ := hm
    rcases Sym2.mem_iff.1 hv with h1 | h1
    · have haU : a ∈ U := h1 ▸ hvU
      have hax : a = x := by by_contra hne; exact ha ⟨hne, haU⟩
      subst hax
      have hbU : b ∉ U := fun hbU => hb ⟨fun e => hab e.symm, hbU⟩
      exact Finset.mem_union_right _
        (Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, hbU, heC⟩, rfl⟩)
    · have hbU : b ∈ U := h1 ▸ hvU
      have hbx : b = x := by by_contra hne; exact hb ⟨hne, hbU⟩
      subst hbx
      have haU : a ∉ U := fun haU => ha ⟨hab, haU⟩
      exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, haU,
        by rw [Sym2.eq_swap]; exact heC⟩, Sym2.eq_swap⟩)

theorem meet_avoid (C : Finset (Sym2 V)) (U : Finset V) :
    C.card ≤ (C.filter fun e => ∃ v ∈ e, v ∈ U).card + (C.filter fun e => ∀ v ∈ e, v ∉ U).card := by
  have h := Finset.card_filter_add_card_filter_not (s := C) (p := fun e => ∃ v ∈ e, v ∈ U)
  have hsub : C.filter (fun e => ¬ ∃ v ∈ e, v ∈ U) ⊆ C.filter (fun e => ∀ v ∈ e, v ∉ U) := fun e he => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 he
    exact Finset.mem_filter.2 ⟨h1, fun v hv hvU => h2 ⟨v, hv, hvU⟩⟩
  have := Finset.card_le_card hsub
  omega

/-- erase accounting: `|C| ≤ |C avoiding U| + 10(|U| − 1) + n_x` -/
theorem nx_lb (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet)
    (hdeg : ∀ v, G.degree v ≤ 10) (U : Finset V) (x : V) (hx : x ∈ U) :
    C.card ≤ (C.filter fun e => ∀ v ∈ e, v ∉ U).card + (U.card - 1) * 10 + (extNbrs C U x).card := by
  have h1 := card_filter_U_add_inducedEdges_le2 G C hC (U.erase x) 10 (fun v _ => hdeg v)
  have h2 := meet_split G C hC U x
  have h3 := meet_avoid C U
  rw [Finset.card_erase_of_mem hx] at h1
  omega

theorem avoid_hD (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (U : Finset V) (t : ℕ)
    (ht : compHalfSum (edgeInducedGraph G C hC.1) U = t) (ht7 : t ≤ 7)
    (hsp : ∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17) :
    (C.filter fun e => ∀ v ∈ e, v ∉ U).card ≤ hD t := by
  have h3 := (avoid_le_del G C hC.1 U).trans (ext_le G hC8 C hC.1 U (by omega) (fun K hK => by convert hsp K hK))
  rw [ht] at h3
  convert h3 <;> rfl

theorem erase_edges (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (v : V) :
    (inducedEdges G (U.erase v)).card + ((inducedEdges G U).filter fun e => v ∈ e).card =
      (inducedEdges G U).card := by
  have heq : inducedEdges G (U.erase v) = (inducedEdges G U).filter (fun e => ¬ v ∈ e) := by
    ext e
    simp only [inducedEdges, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨he, h⟩
      exact ⟨⟨he, fun w hw => (h w hw).2⟩, fun hv => (h v hv).1 rfl⟩
    · rintro ⟨⟨he, h⟩, hv⟩
      exact ⟨he, fun w hw => ⟨fun hwv => hv (hwv ▸ hw), h w hw⟩⟩
  have := Finset.card_filter_add_card_filter_not (s := inducedEdges G U) (p := fun e => v ∈ e)
  rw [heq]
  omega

theorem two_le_sum (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    2 * (inducedEdges G U).card ≤ ∑ v ∈ U, ((inducedEdges G U).filter fun e => v ∈ e).card := by
  rw [← sum_card_filter_mem2]
  calc 2 * (inducedEdges G U).card = ∑ _e ∈ inducedEdges G U, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ e ∈ inducedEdges G U, (U.filter (fun x => x ∈ e)).card := by
      refine Finset.sum_le_sum fun e he => ?_
      obtain ⟨heG, hall⟩ := Finset.mem_filter.mp he
      rcases e with ⟨a, b⟩
      have hne : a ≠ b := G.ne_of_adj ((G.mem_edgeFinset).mp heG)
      have hsub2 : ({a, b} : Finset V) ⊆ U.filter (fun x => x ∈ s(a, b)) := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hall _ (Sym2.mem_mk_left _ _), Sym2.mem_mk_left _ _⟩
        · exact Finset.mem_filter.mpr ⟨hall _ (Sym2.mem_mk_right _ _), Sym2.mem_mk_right _ _⟩
      exact (Finset.card_pair hne) ▸ Finset.card_le_card hsub2

theorem exists_erase_le1 (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (hU : U.card = 5)
    (hE : (inducedEdges G U).card ≤ 3) : ∃ v ∈ U, (inducedEdges G (U.erase v)).card ≤ 1 := by
  by_contra hne
  push Not at hne
  have hs := two_le_sum G U
  have hle : ∑ v ∈ U, ((inducedEdges G U).filter fun e => v ∈ e).card ≤
      ∑ _v ∈ U, ((inducedEdges G U).card - 2) :=
    Finset.sum_le_sum fun v hv => by have := erase_edges G U v; have := hne v hv; omega
  rw [Finset.sum_const, smul_eq_mul, hU] at hle
  obtain ⟨v0, hv0⟩ := Finset.card_pos.1 (by omega : 0 < U.card)
  have := erase_edges G U v0
  have := hne v0 hv0
  omega

theorem pick_cycle (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (hS : S.card = 4)
    (hE : (inducedEdges G S).card ≤ 1) :
    ∃ x : Fin 4 → V, (∀ i, x i ∈ S) ∧ Function.Injective x ∧ ¬ G.Adj (x 0) (x 1) ∧ ¬ G.Adj (x 1) (x 2) ∧
      ¬ G.Adj (x 2) (x 3) ∧ ¬ G.Adj (x 3) (x 0) := by
  obtain ⟨a, ha, b, hb, hab, hall⟩ : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧
      ∀ p ∈ S, ∀ q ∈ S, G.Adj p q → s(p, q) = s(a, b) := by
    rcases Nat.lt_or_ge (inducedEdges G S).card 1 with h0 | h1
    · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < S.card)
      refine ⟨a, ha, b, hb, hab, fun p hp q hq h => ?_⟩
      have hm := mem_ind G hp hq h
      rw [Finset.card_eq_zero.1 (by omega : (inducedEdges G S).card = 0)] at hm
      simp at hm
    · obtain ⟨e0, he0⟩ := Finset.card_eq_one.1 (by omega : (inducedEdges G S).card = 1)
      have hm0 : e0 ∈ inducedEdges G S := by rw [he0]; exact Finset.mem_singleton_self _
      rcases e0 with ⟨a, b⟩
      obtain ⟨hg, hin⟩ := Finset.mem_filter.1 hm0
      refine ⟨a, hin a (Sym2.mem_mk_left a b), b, hin b (Sym2.mem_mk_right a b),
        G.ne_of_adj (G.mem_edgeFinset.1 hg), fun p hp q hq h => ?_⟩
      have hm := mem_ind G hp hq h
      rw [he0] at hm
      exact Finset.mem_singleton.1 hm
  have hcard : ((S.erase a).erase b).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hab.symm, hb⟩), Finset.card_erase_of_mem ha, hS]
  obtain ⟨c, d, hcd, hcdE⟩ := Finset.card_eq_two.1 hcard
  have hc : c ∈ (S.erase a).erase b := by rw [hcdE]; simp
  have hd : d ∈ (S.erase a).erase b := by rw [hcdE]; simp
  simp only [Finset.mem_erase] at hc hd
  obtain ⟨hcb, hca, hcS⟩ := hc
  obtain ⟨hdb, hda, hdS⟩ := hd
  have nadj : ∀ p ∈ S, ∀ q ∈ S, (p ≠ a ∧ p ≠ b) → ¬ G.Adj p q := fun p hp q hq hpab h => by
    rcases Sym2.eq_iff.1 (hall p hp q hq h) with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact hpab.1 h1
    · exact hpab.2 h1
  have hac := hca.symm; have hbc := hcb.symm; have had := hda.symm; have hbd := hdb.symm
  refine ⟨fun i => if i = 0 then a else if i = 1 then c else if i = 2 then b else d,
    fun i => by fin_cases i <;> simpa, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> first | exact absurd h ‹_› | exact absurd h.symm ‹_›
  · simp only [Fin.isValue, if_true, Fin.reduceEq, if_false]
    exact fun h => nadj c hcS a ha ⟨hca, hcb⟩ h.symm
  · simp only [Fin.isValue, if_true, Fin.reduceEq, if_false]
    exact nadj c hcS b hb ⟨hca, hcb⟩
  · simp only [Fin.isValue, if_true, Fin.reduceEq, if_false]
    exact fun h => nadj d hdS b hb ⟨hda, hdb⟩ h.symm
  · simp only [Fin.isValue, if_true, Fin.reduceEq, if_false]
    exact nadj d hdS a ha ⟨hda, hdb⟩

theorem cell51 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 10) (U : Finset V) (hu : U.card = 5)
    (ht : compHalfSum (edgeInducedGraph G C hC.1) U = 1) (hsp : ∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17)
    (hb : C.card + (inducedEdges G U).card ≤ 5 * 10 + hD 1) : C.card ≤ 49 := by
  by_contra hgt
  push Not at hgt
  have h3 := avoid_hD G hC8 C hC U 1 ht (by norm_num) hsp
  have hD1 : hD 1 = 3 := by decide
  rw [hD1] at h3 hb
  have hn : ∀ x ∈ U, 7 ≤ (extNbrs C U x).card := fun x hx => by
    have := nx_lb G C hC.1 hdeg U x hx
    rw [hu] at this
    omega
  have hE : (inducedEdges G U).card ≤ 3 := by omega
  obtain ⟨v, hv, hv1⟩ := exists_erase_le1 G U hu hE
  obtain ⟨x, hxS, hinj, h01, h12, h23, h30⟩ :=
    pick_cycle G (U.erase v) (by rw [Finset.card_erase_of_mem hv, hu]) hv1
  exact c4_cyc G hC8 C hC U x (fun i => Finset.mem_of_mem_erase (hxS i)) hinj h01 h12 h23 h30
    (fun i => (hn _ (Finset.mem_of_mem_erase (hxS i))).trans' (by norm_num))

end K4D10F
end
