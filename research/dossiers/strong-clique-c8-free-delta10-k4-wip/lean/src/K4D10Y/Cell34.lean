module

public import K4D10Y.Path5
public import K4D10F.Cell25
public import K4D10G.Cell43.Setup
public import K4D10G.Cell43.K7

/-!
K4D10Y.Cell34 — cell (3,4) at Δ = 10, all sub-cases except the single 8/9-vertex exterior component
(PROOF §G/§J; native, Neon review pending).
Accounting: |C| ≤ inK(U) + Σ n + avoid, inK ≤ e(G[U]), Σ n ≤ 30 − 2 e(G[U]), so |C| ≥ 50 forces avoid ≥ 20 + e(G[U]).
`comp34`: with T = 4 and ≥ 20 exterior C-edges, H − U is (i) one 8/9-vertex component holding every exterior C-edge,
(ii) two C-complete 5-sets, or (iii) a C-complete triangle plus a 7-set missing ≤ 4 C-pairs (component bound LADDER).
(ii) and (iii) give a C₈ (`case22`, `case31`): strong-cliqueness gives two disjoint cross G-edges x1y1, x2y2, closed by an
x1…x2 path on the A side and a y2…y1 path on the B side (5 + 3 resp. 3 + 5 vertices; `k7_p5` for the 7-set).
`cell34_of_big`: OpenCell (3,4) from `Big34` (the remaining case (i)).
-/

@[expose] public section
namespace K4D10Y
open SimpleGraph KGen K4D10M K4D10G.Cell43 K4D10F K4D10W

section
open scoped Classical
variable {V : Type*} [Fintype V]

theorem P_tab : ∀ n : Fin 10, (n.1 / 2 ≤ 1 → Lad.P n.1 ≤ 6 * (n.1 / 2)) ∧ (n.1 / 2 = 1 → 6 ≤ Lad.P n.1 → n.1 = 3) ∧
    (n.1 / 2 = 2 → Lad.P n.1 ≤ 20) ∧ (n.1 / 2 = 2 → 14 ≤ Lad.P n.1 → n.1 = 5) ∧ (n.1 / 2 = 3 → Lad.P n.1 ≤ 34) ∧
    (n.1 / 2 = 3 → 33 ≤ Lad.P n.1 → n.1 = 7) ∧ (1 ≤ n.1 → n.1 / 2 = 0 → Lad.P n.1 = 0) := by decide

theorem P_tab' (n : ℕ) (h : n < 10) : (n / 2 ≤ 1 → Lad.P n ≤ 6 * (n / 2)) ∧ (n / 2 = 1 → 6 ≤ Lad.P n → n = 3) ∧
    (n / 2 = 2 → Lad.P n ≤ 20) ∧ (n / 2 = 2 → 14 ≤ Lad.P n → n = 5) ∧ (n / 2 = 3 → Lad.P n ≤ 34) ∧
    (n / 2 = 3 → 33 ≤ Lad.P n → n = 7) ∧ (1 ≤ n → n / 2 = 0 → Lad.P n = 0) := P_tab ⟨n, h⟩

theorem comp_complete (G : SimpleGraph V) (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet) (U : Finset V)
    (c : (delGraph (edgeInducedGraph G C hC) U).ConnectedComponent)
    (h : ((delGraph (edgeInducedGraph G C hC) U).induce c.supp).edgeFinset.card = c.supp.ncard.choose 2) :
    ∀ p ∈ cset G C hC U c, ∀ q ∈ cset G C hC U c, p ≠ q → s(p, q) ∈ C := by
  intro p hp q hq hpq
  obtain ⟨hpv, hpc⟩ := (Finset.mem_filter.1 hp).2
  obtain ⟨hqv, hqc⟩ := (Finset.mem_filter.1 hq).2
  have hcard : Fintype.card c.supp = c.supp.ncard := by rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
  have hJ := complete_of_card ((delGraph (edgeInducedGraph G C hC) U).induce c.supp) (by rw [hcard]; exact h)
    ⟨⟨p, hpv⟩, hpc⟩ ⟨⟨q, hqv⟩, hqc⟩ (fun e => hpq (by simpa using congrArg (fun x => x.1.1) e))
  exact (del_adj G C hC U).1 hJ

theorem comp_inK (G : SimpleGraph V) (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet) (U : Finset V)
    (c : (delGraph (edgeInducedGraph G C hC) U).ConnectedComponent) :
    ((delGraph (edgeInducedGraph G C hC) U).induce c.supp).edgeFinset.card ≤ (inK C (cset G C hC U c)).card := by
  refine Finset.card_le_card_of_injOn (fun x => Sym2.map (fun v => v.1.1) x) ?_ ?_
  · intro x hx
    have hx' := Finset.mem_coe.1 hx
    induction x using Sym2.ind with
    | _ a b =>
      have hab : ((delGraph (edgeInducedGraph G C hC) U).induce c.supp).Adj a b := by simpa using hx'
      simp only [Sym2.map_mk]
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨(del_adj G C hC U).1 (by simpa using hab), ?_⟩)
      intro v hv
      rcases Sym2.mem_iff.1 hv with rfl | rfl
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, a.1.2, a.2⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, b.1.2, b.2⟩
  · intro x _ y _ hxy
    exact Sym2.map.injective (fun a b h => Subtype.ext (Subtype.ext h)) hxy

theorem miss_of_inK (G : SimpleGraph V) (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet) (K : Finset V)
    (hK : K.card = 7) (h17 : 17 ≤ (inK C K).card) :
    ∃ M : Finset (Sym2 V), M.card ≤ 4 ∧ ∀ p ∈ K, ∀ q ∈ K, p ≠ q → s(p, q) ∉ C → s(p, q) ∈ M := by
  set S := inK C K with hS
  have hloop : ∀ v, s(v, v) ∉ C := fun v h => G.loopless.irrefl _ (hC _ h)
  let P := K.sym2 \ K.image fun a => s(a, a)
  have hSP : S ⊆ P := by
    intro x hx
    obtain ⟨hxC, hall⟩ := Finset.mem_filter.1 hx
    induction x using Sym2.ind with
    | _ v w =>
      refine Finset.mem_sdiff.2 ⟨Finset.mk_mem_sym2_iff.2 ⟨hall v (Sym2.mem_mk_left v w),
        hall w (Sym2.mem_mk_right v w)⟩, ?_⟩
      intro h
      obtain ⟨a, -, ha⟩ := Finset.mem_image.1 h
      have hvw : v = w := by
        rcases Sym2.eq_iff.1 ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [← h1, ← h2]
      subst hvw; exact hloop _ hxC
  have hPc : P.card = 21 := by
    show (K.sym2 \ K.image fun a => s(a, a)).card = 21
    rw [pairs_card, hK]; decide
  refine ⟨P \ S, ?_, fun p hp q hq hpq hn => Finset.mem_sdiff.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mk_mem_sym2_iff.2 ⟨hp, hq⟩, ?_⟩, ?_⟩⟩
  · rw [Finset.card_sdiff_of_subset hSP]; omega
  · intro h
    obtain ⟨a, -, ha⟩ := Finset.mem_image.1 h
    rcases Sym2.eq_iff.1 ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hpq (by rw [← h1, ← h2])
  · intro h
    exact hn (Finset.mem_filter.1 h).1

theorem cset_disj (G : SimpleGraph V) (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet) (U : Finset V)
    (c1 c2 : (delGraph (edgeInducedGraph G C hC) U).ConnectedComponent) (hne : c1 ≠ c2) :
    ∀ a ∈ cset G C hC U c1, a ∉ cset G C hC U c2 := by
  intro a h1 h2
  obtain ⟨hv1, hc1⟩ := (Finset.mem_filter.1 h1).2
  obtain ⟨hv2, hc2⟩ := (Finset.mem_filter.1 h2).2
  rw [ConnectedComponent.mem_supp_iff] at hc1 hc2
  exact hne (hc1.symm.trans hc2)

theorem cset_notU (G : SimpleGraph V) (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet) (U : Finset V)
    (c : (delGraph (edgeInducedGraph G C hC) U).ConnectedComponent) : ∀ q ∈ cset G C hC U c, q ∉ U := by
  intro q hq
  obtain ⟨hv, -⟩ := (Finset.mem_filter.1 hq).2
  exact (del_mem G C hC U).1 hv

/-- (3,4) exterior shapes. -/
theorem comp34 (G : SimpleGraph V) (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet)
    (U : Finset V) (hsp : ∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17)
    (hT : compHalfSum (edgeInducedGraph G C hC) U = 4) (hE : 20 ≤ (C.filter fun e => ∀ v ∈ e, v ∉ U).card) :
    (∃ Q : Finset V, (Q.card = 8 ∨ Q.card = 9) ∧ (∀ q ∈ Q, q ∉ U) ∧ ∀ e ∈ C, (∀ v ∈ e, v ∉ U) → ∀ v ∈ e, v ∈ Q) ∨
    (∃ A B : Finset V, A.card = 5 ∧ B.card = 5 ∧ (∀ a ∈ A, a ∉ B) ∧
      (∀ p ∈ A, ∀ q ∈ A, p ≠ q → s(p, q) ∈ C) ∧ (∀ p ∈ B, ∀ q ∈ B, p ≠ q → s(p, q) ∈ C)) ∨
    (∃ A B : Finset V, A.card = 3 ∧ B.card = 7 ∧ (∀ a ∈ A, a ∉ B) ∧
      (∀ p ∈ A, ∀ q ∈ A, p ≠ q → s(p, q) ∈ C) ∧
      ∃ M : Finset (Sym2 V), M.card ≤ 4 ∧ ∀ p ∈ B, ∀ q ∈ B, p ≠ q → s(p, q) ∉ C → s(p, q) ∈ M) := by
  set DD := delGraph (edgeInducedGraph G C hC) U with hDD
  have hEd : 20 ≤ ∑ c : DD.ConnectedComponent, (DD.induce c.supp).edgeFinset.card :=
    hE.trans ((avoid_le_del G C hC U).trans (card_edgeFinset_delGraph_eq_sum_components (edgeInducedGraph G C hC) U).le)
  have hTs : ∑ c : DD.ConnectedComponent, c.supp.ncard / 2 = 4 := hT
  have hle : ∀ c : DD.ConnectedComponent, c.supp.ncard / 2 ≤ 4 := fun c => by
    have := Finset.single_le_sum (f := fun c : DD.ConnectedComponent => c.supp.ncard / 2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
    try simp only at this
    omega
  have hpos : ∀ c : DD.ConnectedComponent, 1 ≤ c.supp.ncard := fun c => by
    obtain ⟨v, hv⟩ := Quot.exists_rep c
    have hmem : v ∈ c.supp := by rw [ConnectedComponent.mem_supp_iff]; exact hv
    exact (Set.ncard_pos (Set.toFinite _)).2 ⟨v, hmem⟩
  have hP : ∀ c : DD.ConnectedComponent, 2 * (DD.induce c.supp).edgeFinset.card ≤ Lad.P c.supp.ncard :=
    fun c => comp_P G hC8 C hC U hsp c (by have := hle c; omega)
  have tab := fun c : DD.ConnectedComponent => P_tab' c.supp.ncard (by have := hle c; omega)
  have h01 : ∀ c : DD.ConnectedComponent, c.supp.ncard / 2 ≤ 1 →
      (DD.induce c.supp).edgeFinset.card ≤ 3 * (c.supp.ncard / 2) := fun c h => by
    have := hP c; have := (tab c).1 h; omega
  have hzero : ∀ c : DD.ConnectedComponent, c.supp.ncard / 2 = 0 → (DD.induce c.supp).edgeFinset.card = 0 :=
    fun c h => by have := hP c; have := (tab c).2.2.2.2.2.2 (hpos c) h; omega
  have hcomp : ∀ c : DD.ConnectedComponent, (DD.induce c.supp).edgeFinset.card = c.supp.ncard.choose 2 →
      ∀ p ∈ cset G C hC U c, ∀ q ∈ cset G C hC U c, p ≠ q → s(p, q) ∈ C := fun c h => comp_complete G C hC U c h
  -- split off one component
  have split : ∀ c0 : DD.ConnectedComponent,
      c0.supp.ncard / 2 + ∑ c ∈ Finset.univ.erase c0, c.supp.ncard / 2 = 4 ∧
      20 ≤ (DD.induce c0.supp).edgeFinset.card + ∑ c ∈ Finset.univ.erase c0, (DD.induce c.supp).edgeFinset.card := by
    intro c0
    have h1 := Finset.add_sum_erase Finset.univ (fun c : DD.ConnectedComponent => c.supp.ncard / 2) (Finset.mem_univ c0)
    have h2 := Finset.add_sum_erase Finset.univ (fun c : DD.ConnectedComponent => (DD.induce c.supp).edgeFinset.card)
      (Finset.mem_univ c0)
    try simp only at h1 h2
    omega
  have restle : ∀ (s : Finset DD.ConnectedComponent), (∀ c ∈ s, c.supp.ncard / 2 ≤ 1) →
      ∑ c ∈ s, (DD.induce c.supp).edgeFinset.card ≤ 3 * ∑ c ∈ s, c.supp.ncard / 2 := fun s hs => by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun c hc => h01 c (hs c hc)
  have restz : ∀ (s : Finset DD.ConnectedComponent), ∑ c ∈ s, c.supp.ncard / 2 = 0 →
      ∑ c ∈ s, (DD.induce c.supp).edgeFinset.card = 0 := fun s hs =>
    Finset.sum_eq_zero fun c hc => hzero c (Finset.sum_eq_zero_iff.1 hs c hc)
  have single : ∀ (s : Finset DD.ConnectedComponent) (c : DD.ConnectedComponent), c ∈ s →
      c.supp.ncard / 2 ≤ ∑ c ∈ s, c.supp.ncard / 2 := fun s c hc =>
    Finset.single_le_sum (f := fun c : DD.ConnectedComponent => c.supp.ncard / 2) (fun _ _ => Nat.zero_le _) hc
  by_cases h4 : ∃ c0 : DD.ConnectedComponent, c0.supp.ncard / 2 = 4
  · left
    obtain ⟨c0, hc0⟩ := h4
    obtain ⟨hs1, -⟩ := split c0
    have hz : ∀ c, c ≠ c0 → (DD.induce c.supp).edgeFinset.card = 0 := fun c hne => by
      have := single _ c (Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩)
      exact hzero c (by omega)
    refine ⟨cset G C hC U c0, by rw [cset_card]; omega, cset_notU G C hC U c0, ?_⟩
    intro e he heU v hv
    induction e using Sym2.ind with
    | _ a b =>
      have haU := heU a (Sym2.mem_mk_left a b)
      have hbU := heU b (Sym2.mem_mk_right a b)
      have ha' := (del_mem G C hC U).2 haU
      have hb' := (del_mem G C hC U).2 hbU
      have hadj : DD.Adj ⟨a, ha'⟩ ⟨b, hb'⟩ := (del_adj G C hC U).2 he
      have hp : 1 ≤ (DD.induce (DD.connectedComponentMk ⟨a, ha'⟩).supp).edgeFinset.card := ec_pos G C hC U hadj
      have hcomp : DD.connectedComponentMk ⟨a, ha'⟩ = c0 := by
        by_contra hne
        have h0 := hz _ hne
        omega
      have hcomp' : DD.connectedComponentMk ⟨b, hb'⟩ = c0 := by
        rw [← hcomp]; exact (ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm
      rcases Sym2.mem_iff.1 hv with rfl | rfl
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ha', by rw [ConnectedComponent.mem_supp_iff]; exact hcomp⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hb', by rw [ConnectedComponent.mem_supp_iff]; exact hcomp'⟩
  push Not at h4
  by_cases h3 : ∃ c0 : DD.ConnectedComponent, c0.supp.ncard / 2 = 3
  · right; right
    obtain ⟨c0, hc0⟩ := h3
    obtain ⟨hs1, hs2⟩ := split c0
    have hr1 : ∀ c ∈ Finset.univ.erase c0, c.supp.ncard / 2 ≤ 1 := fun c hc => by
      have := single _ c hc; omega
    have hrest := restle _ hr1
    have he0 : (DD.induce c0.supp).edgeFinset.card ≤ 17 := by
      have := hP c0; have := (tab c0).2.2.2.2.1 hc0; omega
    have hn7 : c0.supp.ncard = 7 := by
      have := hP c0; exact (tab c0).2.2.2.2.2.1 hc0 (by omega)
    obtain ⟨c1, hc1, hc1e⟩ : ∃ c1 ∈ Finset.univ.erase c0, 1 ≤ (DD.induce c1.supp).edgeFinset.card := by
      by_contra hno
      push Not at hno
      have : ∑ c ∈ Finset.univ.erase c0, (DD.induce c.supp).edgeFinset.card = 0 :=
        Finset.sum_eq_zero fun c hc => by have := hno c hc; omega
      omega
    have hh1 : c1.supp.ncard / 2 = 1 := by
      have := hr1 c1 hc1
      rcases (by omega : c1.supp.ncard / 2 = 0 ∨ c1.supp.ncard / 2 = 1) with h | h
      · have := hzero c1 h; omega
      · exact h
    have hrr := Finset.add_sum_erase (Finset.univ.erase c0) (fun c : DD.ConnectedComponent => c.supp.ncard / 2) hc1
    have hrr2 := Finset.add_sum_erase (Finset.univ.erase c0)
      (fun c : DD.ConnectedComponent => (DD.induce c.supp).edgeFinset.card) hc1
    try simp only at hrr hrr2
    have hz2 := restz ((Finset.univ.erase c0).erase c1) (by omega)
    have he1 : 3 ≤ (DD.induce c1.supp).edgeFinset.card := by omega
    have hn3 : c1.supp.ncard = 3 := by
      have := hP c1; exact (tab c1).2.1 hh1 (by omega)
    have hne : c1 ≠ c0 := (Finset.mem_erase.1 hc1).1
    have he1' : (DD.induce c1.supp).edgeFinset.card = c1.supp.ncard.choose 2 := by
      have := h01 c1 (by omega); rw [hn3, show Nat.choose 3 2 = 3 from rfl]; omega
    obtain ⟨M, hM4, hM⟩ := miss_of_inK G C hC (cset G C hC U c0) (by rw [cset_card, hn7])
      (by have hk : (DD.induce c0.supp).edgeFinset.card ≤ (inK C (cset G C hC U c0)).card := comp_inK G C hC U c0; omega)
    exact ⟨cset G C hC U c1, cset G C hC U c0, by rw [cset_card, hn3], by rw [cset_card, hn7],
      cset_disj G C hC U c1 c0 hne, hcomp c1 he1', M, hM4, hM⟩
  push Not at h3
  by_cases h2 : ∃ c0 : DD.ConnectedComponent, c0.supp.ncard / 2 = 2
  · right; left
    obtain ⟨c0, hc0⟩ := h2
    obtain ⟨hs1, hs2⟩ := split c0
    have he0 : (DD.induce c0.supp).edgeFinset.card ≤ 10 := by
      have := hP c0; have := (tab c0).2.2.1 hc0; omega
    by_cases h22 : ∃ c1 ∈ Finset.univ.erase c0, c1.supp.ncard / 2 = 2
    · obtain ⟨c1, hc1, hh1⟩ := h22
      have hrr := Finset.add_sum_erase (Finset.univ.erase c0) (fun c : DD.ConnectedComponent => c.supp.ncard / 2) hc1
      have hrr2 := Finset.add_sum_erase (Finset.univ.erase c0)
        (fun c : DD.ConnectedComponent => (DD.induce c.supp).edgeFinset.card) hc1
      try simp only at hrr hrr2
      have hz2 := restz ((Finset.univ.erase c0).erase c1) (by omega)
      have he1 : (DD.induce c1.supp).edgeFinset.card ≤ 10 := by
        have := hP c1; have := (tab c1).2.2.1 hh1; omega
      have hn0 : c0.supp.ncard = 5 := by have := hP c0; exact (tab c0).2.2.2.1 hc0 (by omega)
      have hn1 : c1.supp.ncard = 5 := by have := hP c1; exact (tab c1).2.2.2.1 hh1 (by omega)
      have hne : c0 ≠ c1 := fun h => (Finset.mem_erase.1 hc1).1 h.symm
      have hc5 : Nat.choose 5 2 = 10 := by decide
      exact ⟨cset G C hC U c0, cset G C hC U c1, by rw [cset_card, hn0], by rw [cset_card, hn1],
        cset_disj G C hC U c0 c1 hne, hcomp c0 (by rw [hn0, hc5]; omega), hcomp c1 (by rw [hn1, hc5]; omega)⟩
    · push Not at h22
      exfalso
      have hr1 : ∀ c ∈ Finset.univ.erase c0, c.supp.ncard / 2 ≤ 1 := fun c hc => by
        have := single _ c hc; have := h22 c hc; have := h3 c; have := h4 c; omega
      have := restle _ hr1
      omega
  · push Not at h2
    exfalso
    have hr1 : ∀ c ∈ (Finset.univ : Finset DD.ConnectedComponent), c.supp.ncard / 2 ≤ 1 := fun c _ => by
      have := hle c; have := h2 c; have := h3 c; have := h4 c; omega
    have := restle _ hr1
    omega

end

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem pick (s : Finset V) (L : List V) (h : L.length < s.card) : ∃ w ∈ s, w ∉ L := by
  by_contra hno
  push Not at hno
  have h1 : s ⊆ L.toFinset := fun w hw => List.mem_toFinset.2 (hno w hw)
  have := (Finset.card_le_card h1).trans (List.toFinset_card_le L)
  omega

/-- two disjoint C-edge-rich sets with a C-edge avoiding any vertex: two disjoint cross G-edges. -/
theorem cross (G C2 : SimpleGraph V) (hsc : SC G C2) (A B : Finset V) (hdis : ∀ a ∈ A, a ∉ B)
    (hA : ∀ z, ∃ p ∈ A, ∃ q ∈ A, p ≠ z ∧ q ≠ z ∧ C2.Adj p q)
    (hB : ∀ z, ∃ p ∈ B, ∃ q ∈ B, p ≠ z ∧ q ≠ z ∧ C2.Adj p q) (z0 : V) :
    ∃ x1 ∈ A, ∃ x2 ∈ A, ∃ y1 ∈ B, ∃ y2 ∈ B, x1 ≠ x2 ∧ y1 ≠ y2 ∧ G.Adj x1 y1 ∧ G.Adj x2 y2 := by
  have ne : ∀ {a b}, a ∈ A → b ∈ B → a ≠ b := fun ha hb h => hdis _ ha (h ▸ hb)
  have one : ∀ zA zB, ∃ x ∈ A, ∃ y ∈ B, x ≠ zA ∧ y ≠ zB ∧ G.Adj x y := by
    intro zA zB
    obtain ⟨p, hp, q, hq, hpz, hqz, hpq⟩ := hA zA
    obtain ⟨r, hr, t, ht, hrz, htz, hrt⟩ := hB zB
    rcases hsc.2 p q r t hpq hrt with h | h | h | h | h | h | h | h
    · exact absurd h (ne hp hr)
    · exact absurd h (ne hp ht)
    · exact absurd h (ne hq hr)
    · exact absurd h (ne hq ht)
    · exact ⟨p, hp, r, hr, hpz, hrz, h⟩
    · exact ⟨p, hp, t, ht, hpz, htz, h⟩
    · exact ⟨q, hq, r, hr, hqz, hrz, h⟩
    · exact ⟨q, hq, t, ht, hqz, htz, h⟩
  obtain ⟨x1, hx1, y1, hy1, -, -, h1⟩ := one z0 z0
  obtain ⟨x2, hx2, y2, hy2, h12, h12', h2⟩ := one x1 y1
  exact ⟨x1, hx1, x2, hx2, y1, hy1, y2, hy2, Ne.symm h12, Ne.symm h12', h1, h2⟩

theorem edge_of_complete (C2 : SimpleGraph V) (A : Finset V) (hA : 2 < A.card)
    (hc : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → C2.Adj p q) : ∀ z, ∃ p ∈ A, ∃ q ∈ A, p ≠ z ∧ q ≠ z ∧ C2.Adj p q := by
  intro z
  obtain ⟨p, hp, hpz⟩ := pick A [z] (by simp only [List.length_nil, List.length_cons]; omega)
  obtain ⟨q, hq, hqz⟩ := pick A [z, p] (by simp only [List.length_nil, List.length_cons]; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hpz hqz
  exact ⟨p, hp, q, hq, hpz, hqz.1, hc p hp q hq (Ne.symm hqz.2)⟩

/-- (3,4) [2,2]: two C-complete 5-sets outside each other give a C₈. -/
theorem case22 (G : SimpleGraph V) (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C)
    (A B : Finset V) (hA5 : A.card = 5) (hB5 : B.card = 5) (hdis : ∀ a ∈ A, a ∉ B)
    (hAc : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → s(p, q) ∈ C) (hBc : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → s(p, q) ∈ C) : False := by
  set C2 := edgeInducedGraph G C hC.1
  have hsc := sc_of G C hC
  have hfree := free_of G hC8
  have gA : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → G.Adj p q := fun p hp q hq h => G.mem_edgeSet.1 (hC.1 _ (hAc p hp q hq h))
  have gB : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → G.Adj p q := fun p hp q hq h => G.mem_edgeSet.1 (hC.1 _ (hBc p hp q hq h))
  obtain ⟨z0, -, -⟩ := pick A [] (by simp only [List.length_nil, List.length_cons]; omega)
  obtain ⟨x1, hx1, x2, hx2, y1, hy1, y2, hy2, hx12, hy12, e1, e2⟩ :=
    cross G C2 hsc A B hdis (edge_of_complete C2 A (by omega) hAc) (edge_of_complete C2 B (by omega) hBc) z0
  obtain ⟨a, ha, haL⟩ := pick A [x1, x2] (by simp only [List.length_nil, List.length_cons]; omega)
  obtain ⟨b, hb, hbL⟩ := pick A [x1, x2, a] (by simp only [List.length_nil, List.length_cons]; omega)
  obtain ⟨c, hc, hcL⟩ := pick A [x1, x2, a, b] (by simp only [List.length_nil, List.length_cons]; omega)
  obtain ⟨z, hz, hzL⟩ := pick B [y1, y2] (by simp only [List.length_nil, List.length_cons]; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at haL hbL hcL hzL
  obtain ⟨ha1, ha2⟩ := haL
  obtain ⟨hb1, hb2, hba⟩ := hbL
  obtain ⟨hc1, hc2, hca, hcb⟩ := hcL
  obtain ⟨hz1, hz2⟩ := hzL
  have ne : ∀ {p q}, p ∈ A → q ∈ B → p ≠ q := fun hp hq h => hdis _ hp (h ▸ hq)
  have := ne hx1 hy1; have := ne hx1 hy2; have := ne hx1 hz; have := ne hx2 hy1; have := ne hx2 hy2
  have := ne hx2 hz; have := ne ha hy1; have := ne ha hy2; have := ne ha hz; have := ne hb hy1; have := ne hb hy2
  have := ne hb hz; have := ne hc hy1; have := ne hc hy2; have := ne hc hz
  refine hfree (c8_list G x1 a b c x2 y2 z y1 ?_ (gA x1 hx1 a ha (Ne.symm ha1)) (gA a ha b hb (Ne.symm hba))
    (gA b hb c hc (Ne.symm hcb)) (gA c hc x2 hx2 hc2) e2 (gB y2 hy2 z hz (Ne.symm hz2)) (gB z hz y1 hy1 hz1) e1.symm)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
  repeat' apply And.intro
  all_goals first | assumption | exact Ne.symm ‹_› | exact not_false

/-- (3,4) [3,1]: a C-complete triangle and a 7-set missing ≤ 4 C-pairs, outside each other, give a C₈. -/
theorem case31 (G : SimpleGraph V) (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C)
    (A B : Finset V) (hA3 : A.card = 3) (hB7 : B.card = 7) (hdis : ∀ a ∈ A, a ∉ B)
    (hAc : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → s(p, q) ∈ C) (M : Finset (Sym2 V)) (hM4 : M.card ≤ 4)
    (hM : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → s(p, q) ∉ C → s(p, q) ∈ M) : False := by
  set C2 := edgeInducedGraph G C hC.1
  have hsc := sc_of G C hC
  have hfree := free_of G hC8
  have hMiss : Miss4 C2 B M := ⟨hM4, fun p hp q hq hpq hn => hM p hp q hq hpq hn⟩
  have g2 : ∀ {p q}, C2.Adj p q → G.Adj p q := fun h => G.mem_edgeSet.1 (hC.1 _ h)
  have gA : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → G.Adj p q := fun p hp q hq h => G.mem_edgeSet.1 (hC.1 _ (hAc p hp q hq h))
  have hBe : ∀ z, ∃ p ∈ B, ∃ q ∈ B, p ≠ z ∧ q ≠ z ∧ C2.Adj p q := by
    intro z
    obtain ⟨p, hp, hpz⟩ := pick B [z] (by simp only [List.length_nil, List.length_cons]; omega)
    obtain ⟨q, hq, hqz⟩ := pick B [z, p] (by simp only [List.length_nil, List.length_cons]; omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hpz hqz
    obtain ⟨v1, v2, v3, m1, m2, m3, hnd, e1, e2, e3, e4⟩ := k7_p5 C2 B hB7 M hMiss p q hp hq (Ne.symm hqz.2)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd
    by_cases hv1 : v1 = z
    · subst hv1
      exact ⟨v2, m2, v3, m3, Ne.symm hnd.2.1.1, Ne.symm hnd.2.1.2.1, e3⟩
    · exact ⟨p, hp, v1, m1, hpz, hv1, e1⟩
  obtain ⟨z0, -, -⟩ := pick A [] (by simp only [List.length_nil, List.length_cons]; omega)
  obtain ⟨x1, hx1, x2, hx2, y1, hy1, y2, hy2, hx12, hy12, e1, e2⟩ :=
    cross G C2 hsc A B hdis (edge_of_complete C2 A (by omega) hAc) hBe z0
  obtain ⟨x3, hx3, hx3L⟩ := pick A [x1, x2] (by simp only [List.length_nil, List.length_cons]; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx3L
  obtain ⟨h31, h32⟩ := hx3L
  obtain ⟨a, b, c, ma, mb, mc, hnd, f1, f2, f3, f4⟩ := k7_p5 C2 B hB7 M hMiss y2 y1 hy2 hy1 (Ne.symm hy12)
  have n10' : c ≠ y1 := by intro h; subst h; simp at hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd
  obtain ⟨⟨n1, n2, n3, n4⟩, ⟨n5, n6, n7⟩, ⟨n8, n9⟩, n10⟩ := hnd
  have ne : ∀ {p q}, p ∈ A → q ∈ B → p ≠ q := fun hp hq h => hdis _ hp (h ▸ hq)
  have := ne hx1 hy1; have := ne hx1 hy2; have := ne hx1 ma; have := ne hx1 mb; have := ne hx1 mc
  have := ne hx2 hy1; have := ne hx2 hy2; have := ne hx2 ma; have := ne hx2 mb; have := ne hx2 mc
  have := ne hx3 hy1; have := ne hx3 hy2; have := ne hx3 ma; have := ne hx3 mb; have := ne hx3 mc
  refine hfree (c8_list G x1 x3 x2 y2 a b c y1 ?_ (gA x1 hx1 x3 hx3 (Ne.symm h31)) (gA x3 hx3 x2 hx2 h32) e2
    (g2 f1) (g2 f2) (g2 f3) (g2 f4) e1.symm)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
  repeat' apply And.intro
  all_goals first | assumption | exact Ne.symm ‹_› | exact not_false

/-- the remaining (3,4) case: one 8/9-vertex exterior component carrying all ≥ 20 + e(G[U]) exterior C-edges. -/
def Big34 (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C) : Prop :=
  ∀ U : Finset V, U.card = 3 → compHalfSum (edgeInducedGraph G C hC.1) U = 4 →
    (∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17) →
    ∀ Q : Finset V, (Q.card = 8 ∨ Q.card = 9) → (∀ q ∈ Q, q ∉ U) →
      (∀ e ∈ C, (∀ v ∈ e, v ∉ U) → ∀ v ∈ e, v ∈ Q) →
      20 + (inducedEdges G U).card ≤ (C.filter fun e => ∀ v ∈ e, v ∉ U).card → C.card ≤ 49

/-- cell (3,4), given the 8/9-vertex case `Big34`. -/
theorem cell34_of_big (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 10) (hbig : Big34 G C hC) (U : Finset V)
    (hU : U.card = 3) (ht : compHalfSum (edgeInducedGraph G C hC.1) U = 4)
    (hsp : ∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17) : C.card ≤ 49 := by
  by_contra hgt
  push Not at hgt
  have hA := K4D10W.acct3W C U
  have hI := K4D10W.inK_le_inducedW G C hC.1 U
  have h2E := two_le_sum G U
  have hsE := Finset.sum_le_sum (s := U) fun x _ => K4D10W.edgesAt_le G U x
  have hN : ∀ x, (extNbrs C U x).card + (U.filter (G.Adj x)).card ≤ 10 := fun x => by
    have hdis : Disjoint (extNbrs C U x) (U.filter (G.Adj x)) :=
      Finset.disjoint_left.2 fun w h1 h2 => (Finset.mem_filter.1 h1).2.1 (Finset.mem_filter.1 h2).1
    have e := Finset.card_union_add_card_inter (extNbrs C U x) (U.filter (G.Adj x))
    rw [Finset.disjoint_iff_inter_eq_empty.1 hdis, Finset.card_empty] at e
    have hs : extNbrs C U x ∪ U.filter (G.Adj x) ⊆ G.neighborFinset x := fun w hw => by
      rcases Finset.mem_union.1 hw with h | h
      · exact (G.mem_neighborFinset x w).2 (G.mem_edgeSet.1 (hC.1 _ (Finset.mem_filter.1 h).2.2))
      · exact (G.mem_neighborFinset x w).2 (Finset.mem_filter.1 h).2
    have := Finset.card_le_card hs
    rw [G.card_neighborFinset_eq_degree] at this
    have := hdeg x
    omega
  have hsN := Finset.sum_le_sum (s := U) fun x _ => hN x
  rw [Finset.sum_add_distrib, Finset.sum_const, hU, smul_eq_mul] at hsN
  have h20 : 20 + (inducedEdges G U).card ≤ (C.filter fun e => ∀ v ∈ e, v ∉ U).card := by omega
  rcases comp34 G hC8 C hC.1 U (fun K hK => by convert hsp K hK) ht
      (by convert (show 20 ≤ (C.filter fun e => ∀ v ∈ e, v ∉ U).card by omega)) with
    ⟨Q, hQ, hQU, hQin⟩ | ⟨A, B, hA5, hB5, hdis, hAc, hBc⟩ | ⟨A, B, hA3, hB7, hdis, hAc, M, hM4, hM⟩
  · exact absurd (hbig U hU ht hsp Q hQ hQU hQin h20) (by omega)
  · exact case22 G hC8 C hC A B hA5 hB5 hdis hAc hBc
  · exact case31 G hC8 C hC A B hA3 hB7 hdis hAc M hM4 hM

end K4D10Y
end
