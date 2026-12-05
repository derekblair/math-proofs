module

public import K4D9B.DL.Ref
public import K4D9B.Lab
public import K4D9R.TwoK4
public import K4D9R.K5mK3
public import K4D9S.SCCBridge

/-!
K4D9B.DL.Bridge — B3 item 5 `DeltaLe3` at the graph level (native, Neon review pending). For a strong clique `C` of a
C₈-free `G` with 7-sparse `C` and a vertex set `Q` with `5 ≤ |Q| = n ≤ 11` whose `C[Q]`-degrees are ≤ `Dm` and with
`e(C[Q]) ≥ E`: if the `n`-vertex DeltaLe3 trees refute every max-degree `D ∈ [4, min(Dm, n-1)]` (`Ref n D (starL [1..D]) (starL [D+1..n-1])`), then some vertex of `Q` has at most 3
`C`-neighbours in `Q`. Labelling: 0 ↦ a vertex `v₀` of maximum `C[Q]`-degree `D`, 1..D ↦ its neighbours, the rest ↦ its
non-neighbours. Leaves: 8-cycles (C₈-freeness), 9..15-cycles (`K4D9S.SCC.sc_no_cyc`), two disjoint K₄ (`two_k4`),
K₅−e + K₃ (`k5m_k3`), 7 vertices with ≥ 18 edges (7-sparsity).
-/

@[expose] public section
namespace K4D9B.DL
open SimpleGraph KGen K4D10F K4D10S.CS K4D10M K4D9B

variable {V : Type*} [Fintype V] [DecidableEq V]
set_option linter.unusedSectionVars false

theorem sub_one_mod {L u v : ℕ} (hu : u < L) (hv : v < L) (h : (L - v + u) % L = 1) : u = (v + 1) % L := by
  rcases Nat.lt_or_ge u v with huv | huv
  · rw [Nat.mod_eq_of_lt (by omega)] at h
    have : v = L - 1 := by omega
    subst this
    rw [show L - 1 + 1 = L by omega, Nat.mod_self]; omega
  · rw [show L - v + u = (u - v) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
    rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- a cyclic list of `L ≥ 3` distinct vertices with consecutive ones adjacent is a copy of `cycleGraph L` -/
theorem cyc_of_fun (H : SimpleGraph V) (L : ℕ) (hL : 3 ≤ L) (f : ℕ → V) (hinj : ∀ i < L, ∀ j < L, f i = f j → i = j)
    (hadj : ∀ i < L, H.Adj (f i) (f ((i + 1) % L))) : cycleGraph L ⊑ H := by
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 2 := ⟨L - 2, by omega⟩
  refine ⟨⟨⟨fun i => f i.val, fun {u v} huv => ?_⟩, fun u v h => Fin.ext (hinj _ u.2 _ v.2 h)⟩⟩
  rw [cycleGraph_adj] at huv
  rcases huv with h | h
  · have h' := congrArg Fin.val h
    rw [Fin.coe_sub, Fin.val_one] at h'
    have := sub_one_mod u.2 v.2 h'
    show H.Adj (f u.val) (f v.val)
    rw [this]; exact (hadj v.val v.2).symm
  · have h' := congrArg Fin.val h
    rw [Fin.coe_sub, Fin.val_one] at h'
    have := sub_one_mod v.2 u.2 h'
    show H.Adj (f u.val) (f v.val)
    rw [this]; exact hadj u.val u.2

theorem pairsF_get {f : ℕ → ℕ → Bool} {c : List ℕ} {m : ℕ} {skip : ℕ → ℕ → Bool} (h : pairsF f c m skip = true)
    (i j : ℕ) (hij : i < j) (hj : j < m) (hs : skip i j = false) : f (c.getD i 0) (c.getD j 0) = true := by
  simp only [pairsF, List.all_eq_true, List.mem_range] at h
  have := h i (by omega) j hj
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, hs] at this
  rcases this with (h1 | h1) | h1
  · exact absurd hij h1
  · exact absurd h1 (by decide)
  · exact h1

theorem countN (n : ℕ) (Q : Finset V) (e : ℕ → V) (heQ : ∀ i < n, e i ∈ Q)
    (heinj : ∀ i < n, ∀ j < n, e i = e j → i = j) (hesurj : ∀ v ∈ Q, ∃ i < n, e i = v) (P : V → Prop)
    [DecidablePred P] : (Q.filter P).card = ((List.range n).filter (fun j => decide (P (e j)))).length := by
  rw [K4D9B.E9.llen_filter]
  have : Q.filter P = ((Finset.range n).filter (fun j => decide (P (e j)) = true)).image e := by
    ext v; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨hv, hp⟩; obtain ⟨i, hi, rfl⟩ := hesurj v hv; exact ⟨i, ⟨hi, hp⟩, rfl⟩
    · rintro ⟨i, ⟨hi, hp⟩, rfl⟩; exact ⟨heQ i hi, hp⟩
  rw [this, Finset.card_image_of_injOn]
  intro i hi j hj h
  simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hj
  exact heinj i hi.1 j hj.1 h

theorem getD_lt_of {c : List ℕ} {n i : ℕ} (hc : ∀ x ∈ c, x < n) (hi : i < c.length) : c.getD i 0 < n :=
  hc _ (K4D9B.L.getD_mem' hi)

theorem getD_inj {c : List ℕ} (hnd : c.Nodup) {i j : ℕ} (hi : i < c.length) (hj : j < c.length)
    (h : c.getD i 0 = c.getD j 0) : i = j := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hj] at h
  exact (List.Nodup.getElem_inj_iff hnd).1 (by simpa using h)

open Classical in
/-- **DeltaLe3, refutation form** -/
theorem dl_false (n : ℕ) (h5 : 5 ≤ n) (hn : n ≤ 15) (G : SimpleGraph V) (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C)
    (hsp : ∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17) (Q : Finset V) (hQ : Q.card = n)
    (E : ℕ) (hE : E ≤ (inK C Q).card)
    (Dlo : ℕ) (hlo : ∀ D, 4 ≤ D → D < Dlo → n * D < 2 * E)
    (Dm : ℕ) (hdm : ∀ v ∈ Q, (Q.filter ((edgeInducedGraph G C hC.1).Adj v)).card ≤ Dm)
    (hrefs : ∀ D, 4 ≤ D → Dlo ≤ D → D ≤ Dm → D ≤ n - 1 →
      Ref n D E (starL (List.range' 1 D)) (starL (List.range' (D + 1) (n - 1 - D))))
    (hmin : ∀ v ∈ Q, 4 ≤ (Q.filter ((edgeInducedGraph G C hC.1).Adj v)).card) : False := by
  classical
  set H := edgeInducedGraph G C hC.1 with hH
  have hsc := K4D10G.Cell43.sc_of G C hC
  have hfree := K4D10G.Cell43.free_of G hC8
  have hne : Q.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨v0, hv0, hmax⟩ := Finset.exists_max_image Q (fun v => (Q.filter (H.Adj v)).card) hne
  set N := Q.filter (H.Adj v0) with hN
  set M := Q.filter (fun v => v ≠ v0 ∧ ¬ H.Adj v0 v) with hM
  set D := N.card with hD
  have hv0N : v0 ∉ N := by simp [hN]
  have hv0M : v0 ∉ M := by simp [hM]
  have hNM : ∀ v ∈ N, v ∉ M := by
    intro v hv hv'; simp only [hN, hM, Finset.mem_filter] at hv hv'; exact hv'.2.2 hv.2
  have hcard : 1 + D + M.card = n := by
    have hQe : Q = insert v0 (N ∪ M) := by
      ext v; simp only [Finset.mem_insert, Finset.mem_union, hN, hM, Finset.mem_filter]; constructor
      · intro hv
        by_cases h1 : v = v0
        · exact Or.inl h1
        by_cases h2 : H.Adj v0 v
        · exact Or.inr (Or.inl ⟨hv, h2⟩)
        exact Or.inr (Or.inr ⟨hv, h1, h2⟩)
      · rintro (rfl | ⟨hv, _⟩ | ⟨hv, _⟩) <;> assumption
    rw [← hQ, hQe, Finset.card_insert_of_notMem (by simp [hv0N, hv0M]),
      Finset.card_union_of_disjoint (Finset.disjoint_left.2 hNM)]; omega
  have hD4 : 4 ≤ D := hmin v0 hv0
  have hDlo : Dlo ≤ D := by
    by_contra hlt
    push_neg at hlt
    have hEq : inK C Q = inducedEdges H Q := by
      ext x
      induction x using Sym2.ind with
      | _ a b =>
        simp only [inK, inducedEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        rfl
    have h2 : 2 * (inK C Q).card ≤ ∑ x ∈ Q, (Q.filter (H.Adj x)).card := by
      rw [hEq]; exact (K4D10F.two_le_sum H Q).trans (Finset.sum_le_sum (fun x _ => K4D10W.edgesAt_le H Q x))
    have h3 : ∑ x ∈ Q, (Q.filter (H.Adj x)).card ≤ Q.card * D := by
      have := Finset.sum_le_card_nsmul Q (fun x => (Q.filter (H.Adj x)).card) D (fun x hx => hmax x hx)
      simpa using this
    have h4 := hlo D hD4 hlt
    rw [hQ] at h3
    omega
  have hlN : N.toList.length = D := Finset.length_toList N
  have hlM : M.toList.length = n - 1 - D := by rw [Finset.length_toList]; omega
  have hmemN : ∀ j < D, N.toList.getD j v0 ∈ N := fun j hj => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact Finset.mem_toList.1 (List.getElem_mem _)
  have hmemM : ∀ j < n - 1 - D, M.toList.getD j v0 ∈ M := fun j hj => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact Finset.mem_toList.1 (List.getElem_mem _)
  have hinjL : ∀ (l : List V), l.Nodup → ∀ i < l.length, ∀ j < l.length, l.getD i v0 = l.getD j v0 → i = j := by
    intro l hl i hi j hj h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj] at h
    exact (List.Nodup.getElem_inj_iff hl).1 (by simpa using h)
  let e : ℕ → V := fun i => if i = 0 then v0 else if i ≤ D then N.toList.getD (i - 1) v0
    else M.toList.getD (i - 1 - D) v0
  have he0 : e 0 = v0 := by simp [e]
  have heN : ∀ i, 1 ≤ i → i ≤ D → e i ∈ N := fun i h1 h2 => by
    simp only [e, show i ≠ 0 by omega, if_false, h2, if_true]; exact hmemN _ (by omega)
  have heM : ∀ i, D < i → i < n → e i ∈ M := fun i h1 h2 => by
    simp only [e, show i ≠ 0 by omega, if_false, show ¬ i ≤ D by omega]; exact hmemM _ (by omega)
  have hNQ : ∀ v ∈ N, v ∈ Q := fun v hv => (Finset.mem_filter.1 hv).1
  have hMQ : ∀ v ∈ M, v ∈ Q := fun v hv => (Finset.mem_filter.1 hv).1
  have heQ : ∀ i < n, e i ∈ Q := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [he0]; exact hv0
    rcases Nat.lt_or_ge D i with hDi | hDi
    · exact hMQ _ (heM i hDi hi)
    · exact hNQ _ (heN i hi0 hDi)
  have heinj : ∀ i < n, ∀ j < n, e i = e j → i = j := by
    have key : ∀ i < n, 0 < i → e i ≠ v0 := by
      intro i hi hi0 h
      rcases Nat.lt_or_ge D i with hDi | hDi
      · exact hv0M (h ▸ heM i hDi hi)
      · exact hv0N (h ▸ heN i hi0 hDi)
    intro i hi j hj h
    rcases Nat.eq_zero_or_pos i with rfl | hi0 <;> rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rfl
    · exact absurd (h.symm.trans he0) (key j hj hj0)
    · exact absurd (h.trans he0) (key i hi hi0)
    rcases Nat.lt_or_ge D i with hDi | hDi <;> rcases Nat.lt_or_ge D j with hDj | hDj
    · have h' : M.toList.getD (i - 1 - D) v0 = M.toList.getD (j - 1 - D) v0 := by
        simpa [e, show i ≠ 0 by omega, show j ≠ 0 by omega, show ¬ i ≤ D by omega, show ¬ j ≤ D by omega] using h
      have := hinjL _ (Finset.nodup_toList M) _ (by omega) _ (by omega) h'; omega
    · exact absurd (h ▸ heM i hDi hi) (hNM _ (heN j hj0 hDj))
    · exact absurd (h ▸ heN i hi0 hDi) (fun hh => hNM _ hh (heM j hDj hj))
    · have h' : N.toList.getD (i - 1) v0 = N.toList.getD (j - 1) v0 := by
        simpa [e, show i ≠ 0 by omega, show j ≠ 0 by omega, hDi, hDj] using h
      have := hinjL _ (Finset.nodup_toList N) _ (by omega) _ (by omega) h'; omega
  have hesurj : ∀ v ∈ Q, ∃ i < n, e i = v := by
    intro v hv
    by_cases h1 : v = v0
    · exact ⟨0, by omega, by rw [he0, h1]⟩
    by_cases h2 : H.Adj v0 v
    · have hvN : v ∈ N.toList := Finset.mem_toList.2 (Finset.mem_filter.2 ⟨hv, h2⟩)
      obtain ⟨k, hk, hkv⟩ := List.getElem_of_mem hvN
      refine ⟨k + 1, by omega, ?_⟩
      simp only [e, show k + 1 ≠ 0 by omega, if_false, show k + 1 ≤ D by omega, if_true, Nat.add_sub_cancel]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; simpa using hkv
    · have hvM : v ∈ M.toList := Finset.mem_toList.2 (Finset.mem_filter.2 ⟨hv, h1, h2⟩)
      obtain ⟨k, hk, hkv⟩ := List.getElem_of_mem hvM
      refine ⟨k + 1 + D, by omega, ?_⟩
      simp only [e, show k + 1 + D ≠ 0 by omega, if_false, show ¬ k + 1 + D ≤ D by omega,
        show k + 1 + D - 1 - D = k by omega]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; simpa using hkv
  let g : ℕ → ℕ → Bool := fun x y => decide (x < n ∧ y < n ∧ H.Adj (e x) (e y))
  have hgt : ∀ x y, g x y = true ↔ x < n ∧ y < n ∧ H.Adj (e x) (e y) := fun x y => by simp [g]
  have hgE : ∀ x y, g x y = true → H.Adj (e x) (e y) := fun x y h => ((hgt x y).1 h).2.2
  have hdeg : ∀ v < n, ((List.range n).filter (g v)).length = (Q.filter (H.Adj (e v))).card := by
    intro v hv
    rw [countN n Q e heQ heinj hesurj]
    congr 1
    refine List.filter_congr (fun w hw => ?_)
    have hw' := List.mem_range.1 hw
    apply Bool.eq_iff_iff.2; rw [hgt, decide_eq_true_iff]
    exact ⟨fun h => h.2.2, fun h => ⟨hv, hw', h⟩⟩
  have hinjc : ∀ c : List ℕ, c.Nodup → (∀ x ∈ c, x < n) → ∀ i < c.length, ∀ j < c.length,
      e (c.getD i 0) = e (c.getD j 0) → i = j := fun c hnd hlt i hi j hj h =>
    getD_inj hnd hi hj (heinj _ (getD_lt_of hlt hi) _ (getD_lt_of hlt hj) h)
  have hHG : H ⊑ G := ⟨Copy.ofLE _ _ hsc.1⟩
  refine hrefs D hD4 hDlo (hdm v0 hv0) (by omega) g ⟨fun a b => ?_, fun a => ?_, fun v hv => ?_, fun v hv => ?_,
    fun c hc => ?_, fun a b hab => ?_, fun a b hab => ?_, fun s hs => ?_, ?_⟩ ?_
  · apply Bool.eq_iff_iff.2; rw [hgt, hgt]
    exact ⟨fun h => ⟨h.2.1, h.1, h.2.2.symm⟩, fun h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  · cases h : g a a with
    | false => rfl
    | true => exact absurd (hgE a a h) (H.loopless.irrefl _)
  · rw [hdeg v hv]; exact hmin _ (heQ v hv)
  · rw [hdeg v hv]; exact hmax _ (heQ v hv)
  · simp only [cycF, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc
    obtain ⟨⟨⟨⟨h8, hl⟩, hndB⟩, hlt⟩, hw⟩ := hc
    have hnd := nodup_of_nodupB c hndB
    have hlt' : ∀ x ∈ c, x < n := fun x hx => by simpa using hlt x hx
    have hcyc := cyc_of_fun H c.length (by omega) (fun i => e (c.getD i 0)) (hinjc c hnd hlt')
      (fun i hi => hgE _ _ (hw i hi))
    rcases Nat.lt_or_ge c.length 9 with h9 | h9
    · have : c.length = 8 := by omega
      rw [this] at hcyc
      exact hfree (hcyc.trans hHG)
    · exact K4D9S.SCC.sc_no_cyc G H hsc hfree c.length h9 (by omega) hcyc
  · simp only [k4F, Bool.and_eq_true, beq_iff_eq] at hab
    obtain ⟨⟨⟨⟨⟨ha, hb⟩, hndB⟩, hlt⟩, h1⟩, h2⟩ := hab
    have hnd := nodup_of_nodupB _ hndB
    have hlt' : ∀ x ∈ a ++ b, x < n := fun x hx => by simpa using List.all_eq_true.1 hlt x hx
    match a, b, ha, hb, hnd, hlt', h1, h2 with
    | [a0, a1, a2, a3], [b0, b1, b2, b3], _, _, hnd, hlt', h1, h2 =>
      have hl : ∀ x ∈ [a0, a1, a2, a3, b0, b1, b2, b3], x < n := hlt'
      have hm := hnd.map_on (f := e) (fun y hy z hz h => heinj y (hl y hy) z (hl z hz) h)
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil] at hm
      have q := fun i j hij hj => hgE _ _ (pairsF_get h1 i j hij hj rfl)
      have r := fun i j hij hj => hgE _ _ (pairsF_get h2 i j hij hj rfl)
      have x01 : H.Adj _ _ := q 0 1 (by decide) (by decide)
      have x02 : H.Adj _ _ := q 0 2 (by decide) (by decide)
      have x03 : H.Adj _ _ := q 0 3 (by decide) (by decide)
      have x12 : H.Adj _ _ := q 1 2 (by decide) (by decide)
      have x13 : H.Adj _ _ := q 1 3 (by decide) (by decide)
      have x23 : H.Adj _ _ := q 2 3 (by decide) (by decide)
      simp only [List.getD_cons_zero, List.getD_cons_succ] at x01 x02 x03 x12 x13 x23
      have x10 := x01.symm
      have x20 := x02.symm
      have x30 := x03.symm
      have x21 := x12.symm
      have x31 := x13.symm
      have x32 := x23.symm
      have y01 : H.Adj _ _ := r 0 1 (by decide) (by decide)
      have y02 : H.Adj _ _ := r 0 2 (by decide) (by decide)
      have y03 : H.Adj _ _ := r 0 3 (by decide) (by decide)
      have y12 : H.Adj _ _ := r 1 2 (by decide) (by decide)
      have y13 : H.Adj _ _ := r 1 3 (by decide) (by decide)
      have y23 : H.Adj _ _ := r 2 3 (by decide) (by decide)
      simp only [List.getD_cons_zero, List.getD_cons_succ] at y01 y02 y03 y12 y13 y23
      have y10 := y01.symm
      have y20 := y02.symm
      have y30 := y03.symm
      have y21 := y12.symm
      have y31 := y13.symm
      have y32 := y23.symm
      refine K4D9R.two_k4 hsc hfree (e a0) (e a1) (e a2) (e a3) (e b0) (e b1) (e b2) (e b3) hm ?_ ?_
      · intro x hx y hy hxy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
        rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl hxy | assumption
      · intro x hx y hy hxy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
        rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl hxy | assumption
  · simp only [k53F, Bool.and_eq_true, beq_iff_eq] at hab
    obtain ⟨⟨⟨⟨⟨ha, hb⟩, hndB⟩, hlt⟩, h1⟩, h2⟩ := hab
    have hnd := nodup_of_nodupB _ hndB
    have hlt' : ∀ x ∈ a ++ b, x < n := fun x hx => by simpa using List.all_eq_true.1 hlt x hx
    match a, b, ha, hb, hnd, hlt', h1, h2 with
    | [a0, a1, a2, a3, a4], [b0, b1, b2], _, _, hnd, hlt', h1, h2 =>
      have hl : ∀ x ∈ [a0, a1, a2, a3, a4, b0, b1, b2], x < n := hlt'
      have hm := hnd.map_on (f := e) (fun y hy z hz h => heinj y (hl y hy) z (hl z hz) h)
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil] at hm
      have q := fun i j hij hj hs => hgE _ _ (pairsF_get h1 i j hij hj hs)
      have r := fun i j hij hj => hgE _ _ (pairsF_get h2 i j hij hj rfl)
      have x01 : H.Adj _ _ := q 0 1 (by decide) (by decide) rfl
      have x02 : H.Adj _ _ := q 0 2 (by decide) (by decide) rfl
      have x03 : H.Adj _ _ := q 0 3 (by decide) (by decide) rfl
      have x04 : H.Adj _ _ := q 0 4 (by decide) (by decide) rfl
      have x12 : H.Adj _ _ := q 1 2 (by decide) (by decide) rfl
      have x13 : H.Adj _ _ := q 1 3 (by decide) (by decide) rfl
      have x14 : H.Adj _ _ := q 1 4 (by decide) (by decide) rfl
      have x23 : H.Adj _ _ := q 2 3 (by decide) (by decide) rfl
      have x24 : H.Adj _ _ := q 2 4 (by decide) (by decide) rfl
      simp only [List.getD_cons_zero, List.getD_cons_succ] at x01 x02 x03 x04 x12 x13 x14 x23 x24
      have y01 : H.Adj _ _ := r 0 1 (by decide) (by decide)
      have y02 : H.Adj _ _ := r 0 2 (by decide) (by decide)
      have y12 : H.Adj _ _ := r 1 2 (by decide) (by decide)
      simp only [List.getD_cons_zero, List.getD_cons_succ] at y01 y02 y12
      exact K4D9R.k5m_k3 hsc hfree _ _ _ _ _ _ _ _ hm x01 x02 x03 x04 x12 x13 x14 x23 x24 y01 y02 y12
  · simp only [d7F, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hs
    obtain ⟨⟨⟨hlen, hndB⟩, hlt⟩, h18⟩ := hs
    have hnd' := nodup_of_nodupB s hndB
    have hlt' : ∀ x ∈ s, x < n := fun x hx => by simpa using List.all_eq_true.1 hlt x hx
    set K := (s.map e).toFinset with hK
    have hmap : (s.map e).Nodup := hnd'.map_on (fun y hy z hz h => heinj y (hlt' y hy) z (hlt' z hz) h)
    have hKc : K.card = 7 := by rw [hK, List.toFinset_card_of_nodup hmap, List.length_map, hlen]
    have hget : ∀ i, i < 7 → s.getD i 0 ∈ s := fun i hi => K4D9B.L.getD_mem' (by omega)
    rw [K4D9B.E9.ec7f_eq] at h18
    refine Nat.lt_irrefl 17 (lt_of_lt_of_le h18 (le_trans ?_ (hsp K hKc)))
    refine Finset.card_le_card_of_injOn (fun p => s(e (s.getD p.1 0), e (s.getD p.2 0))) ?_ ?_
    · intro p hp
      simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq] at hp
      obtain ⟨⟨h1, h2⟩, -, hg⟩ := hp
      have hadj' := hgE _ _ hg
      simp only [Finset.coe_filter, Set.mem_ofPred_eq]
      refine ⟨hadj', fun v hv => ?_⟩
      rw [Sym2.mem_iff] at hv
      rw [hK, List.mem_toFinset, List.mem_map]
      rcases hv with rfl | rfl
      · exact ⟨_, hget _ h1, rfl⟩
      · exact ⟨_, hget _ h2, rfl⟩
    · intro p hp q hq hpq
      simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq] at hp hq
      obtain ⟨⟨hp1, hp2⟩, hplt, -⟩ := hp
      obtain ⟨⟨hq1, hq2⟩, hqlt, -⟩ := hq
      have hidx : ∀ i j, i < 7 → j < 7 → e (s.getD i 0) = e (s.getD j 0) → i = j :=
        fun i j hi hj h => hinjc s hnd' hlt' i (by omega) j (by omega) h
      simp only [Sym2.eq_iff] at hpq
      rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext (hidx _ _ hp1 hq1 h1) (hidx _ _ hp2 hq2 h2)
      · have := hidx _ _ hp1 hq2 h1; have := hidx _ _ hp2 hq1 h2; omega
  · have hEq : inK C Q = inducedEdges H Q := by
      ext x
      induction x using Sym2.ind with
      | _ a b =>
        simp only [inK, inducedEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        rfl
    have h2 : 2 * (inK C Q).card ≤ ∑ x ∈ Q, (Q.filter (H.Adj x)).card := by
      rw [hEq]; exact (K4D10F.two_le_sum H Q).trans (Finset.sum_le_sum (fun x _ => K4D10W.edgesAt_le H Q x))
    have hsumQ : ∀ f : V → ℕ, ∑ x ∈ Q, f x = ∑ j ∈ Finset.range n, f (e j) := by
      intro f
      have hQi : Q = (Finset.range n).image e := by
        ext v; simp only [Finset.mem_image, Finset.mem_range]
        constructor
        · intro hv; obtain ⟨i, hi, rfl⟩ := hesurj v hv; exact ⟨i, hi, rfl⟩
        · rintro ⟨i, hi, rfl⟩; exact heQ i hi
      rw [hQi, Finset.sum_image (fun i hi j hj h => heinj i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj) h)]
    rw [hsumQ (fun x => (Q.filter (H.Adj x)).card)] at h2
    rw [K4D9B.E9.lsum_range]
    rw [Finset.sum_congr rfl (fun j hj => hdeg j (Finset.mem_range.1 hj))]
    omega
  · intro x y hx hy
    have hl1 : ∀ j ∈ List.range' 1 D, j < 16 := fun j hj => by rw [List.mem_range'_1] at hj; omega
    have hl2 : ∀ j ∈ List.range' (D + 1) (n - 1 - D), j < 16 := fun j hj => by rw [List.mem_range'_1] at hj; omega
    constructor
    · intro hA
      rw [has_starL _ x y hl1 hx hy, List.mem_range'_1, List.mem_range'_1] at hA
      rw [hgt]
      rcases hA with ⟨rfl, hy1, hy2⟩ | ⟨rfl, hx1, hx2⟩
      · refine ⟨by omega, by omega, ?_⟩
        rw [he0]; exact (Finset.mem_filter.1 (heN y hy1 (by omega))).2
      · refine ⟨by omega, by omega, ?_⟩
        rw [he0]; exact (Finset.mem_filter.1 (heN x hx1 (by omega))).2.symm
    · intro hF
      rw [has_starL _ x y hl2 hx hy, List.mem_range'_1, List.mem_range'_1] at hF
      cases hg : g x y with
      | false => rfl
      | true =>
        exfalso
        have hadj := hgE x y hg
        rcases hF with ⟨rfl, hy1, hy2⟩ | ⟨rfl, hx1, hx2⟩
        · rw [he0] at hadj; exact (Finset.mem_filter.1 (heM y (by omega) (by omega))).2.2 hadj
        · rw [he0] at hadj; exact (Finset.mem_filter.1 (heM x (by omega) (by omega))).2.2 hadj.symm

open Classical in
theorem cdeg_le_card (G : SimpleGraph V) (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C) (Q : Finset V)
    (v : V) (hv : v ∈ Q) : (Q.filter ((edgeInducedGraph G C hC.1).Adj v)).card ≤ Q.card - 1 := by
  rw [← Finset.card_erase_of_mem hv]
  refine Finset.card_le_card (fun w hw => ?_)
  obtain ⟨hwQ, hadj⟩ := Finset.mem_filter.1 hw
  exact Finset.mem_erase.2 ⟨fun h => (edgeInducedGraph G C hC.1).loopless.irrefl v (h ▸ hadj), hwQ⟩

open Classical in
theorem cdeg_le_degree (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (Q : Finset V) (v : V) :
    (Q.filter ((edgeInducedGraph G C hC.1).Adj v)).card ≤ G.degree v := by
  rw [← card_neighborFinset_eq_degree]
  refine Finset.card_le_card (fun w hw => ?_)
  rw [mem_neighborFinset]
  exact edgeInducedGraph_le G C hC.1 (Finset.mem_filter.1 hw).2

end K4D9B.DL
end
