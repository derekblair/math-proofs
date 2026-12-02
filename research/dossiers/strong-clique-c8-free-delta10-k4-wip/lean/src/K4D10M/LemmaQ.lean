module

public import K4D10M.LQPath
public import K4D10M.SL

/-!
K4D10M.LemmaQ — Lemma Q (K4D11 §9, restated in PROOF_K4D10 §V; Δ-free) as a Mathlib theorem (native, Neon review pending).
Setting: C ≤ G a strong clique (`SC G C`); Q a 5-set on which C misses ≤ 2 pairs (`Miss C Q M`); W a set disjoint from Q;
x–y–z a G-path (x ≠ z) of vertices outside Q ∪ W; Cx, Cz sets of ≥ 3 C-neighbours of x, z inside Q ∪ W. Then C8 ⊑ G.
-/

@[expose] public section
namespace K4D10M.LQ
open SimpleGraph

variable {V : Type*} [DecidableEq V]

/-- three pairwise C-non-adjacent vertices of Q contradict `Miss` -/
theorem no_indep3 (C : SimpleGraph V) (Q : Finset V) (M : Finset (Sym2 V)) (hM : Miss C Q M)
    (r1 r2 r3 : V) (h1 : r1 ∈ Q) (h2 : r2 ∈ Q) (h3 : r3 ∈ Q) (d12 : r1 ≠ r2) (d13 : r1 ≠ r3) (d23 : r2 ≠ r3)
    (n12 : ¬ C.Adj r1 r2) (n13 : ¬ C.Adj r1 r3) (n23 : ¬ C.Adj r2 r3) : False := by
  have hsub : ({s(r1, r2), s(r1, r3), s(r2, r3)} : Finset (Sym2 V)) ⊆ M := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact hM.2 _ h1 _ h2 d12 n12
    · exact hM.2 _ h1 _ h3 d13 n13
    · exact hM.2 _ h2 _ h3 d23 n23
  have hc : ({s(r1, r2), s(r1, r3), s(r2, r3)} : Finset (Sym2 V)).card = 3 := by
    rw [Finset.card_eq_three]
    refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩
    · intro e; rcases Sym2.eq_iff.1 e with ⟨_, h⟩ | ⟨h, _⟩
      · exact d23 h
      · exact d13 h
    · intro e; rcases Sym2.eq_iff.1 e with ⟨h, _⟩ | ⟨h, _⟩
      · exact d12 h
      · exact d13 h
    · intro e; rcases Sym2.eq_iff.1 e with ⟨h, _⟩ | ⟨h, _⟩
      · exact d12 h
      · exact d13 h
  have := Finset.card_le_card hsub
  have := hM.1
  omega

variable (G C : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V)

def NQ (u : V) : Finset V := Q.filter (G.Adj u)

/-- Cover fact: for a C-edge ua outside Q, N_Q(u) ∪ N_Q(a) has ≥ 3 vertices. -/
theorem cover3 (hsc : SC G C) (hQ : Q.card = 5) (M : Finset (Sym2 V)) (hM : Miss C Q M) (u a : V)
    (hua : C.Adj u a) (hu : u ∉ Q) (ha : a ∉ Q) : 3 ≤ (NQ G Q u ∪ NQ G Q a).card := by
  by_contra hlt
  push Not at hlt
  set X := NQ G Q u ∪ NQ G Q a
  have hsub : X ⊆ Q := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  obtain ⟨r1, h1, r2, h2, r3, h3, d12, d13, d23⟩ := Finset.two_lt_card.1 (by omega : 2 < (Q \ X).card)
  have key : ∀ r s, r ∈ Q \ X → s ∈ Q \ X → ¬ C.Adj r s := by
    intro r s hr hs hrs
    have hrQ := (Finset.mem_sdiff.1 hr).1; have hrX := (Finset.mem_sdiff.1 hr).2
    have hsQ := (Finset.mem_sdiff.1 hs).1; have hsX := (Finset.mem_sdiff.1 hs).2
    have nX : ∀ {w t}, w ∈ Q → t = u ∨ t = a → G.Adj t w → w ∈ X := by
      intro w t hw ht hadj
      rcases ht with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hw, hadj⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hw, hadj⟩)
    rcases hsc.2 u a r s hua hrs with h | h | h | h | h | h | h | h
    · exact hu (h ▸ hrQ)
    · exact hu (h ▸ hsQ)
    · exact ha (h ▸ hrQ)
    · exact ha (h ▸ hsQ)
    · exact hrX (nX hrQ (Or.inl rfl) h)
    · exact hsX (nX hsQ (Or.inl rfl) h)
    · exact hrX (nX hrQ (Or.inr rfl) h)
    · exact hsX (nX hsQ (Or.inr rfl) h)
  exact no_indep3 C Q M hM r1 r2 r3 (Finset.mem_sdiff.1 h1).1 (Finset.mem_sdiff.1 h2).1 (Finset.mem_sdiff.1 h3).1
    d12 d13 d23 (key _ _ h1 h2) (key _ _ h1 h3) (key _ _ h2 h3)

theorem nodupQO (L1 L2 : List V) (h1 : L1.Nodup) (h2 : L2.Nodup) (hq : ∀ v ∈ L1, v ∈ Q) (ho : ∀ v ∈ L2, v ∉ Q) :
    (L1 ++ L2).Nodup :=
  List.nodup_append.2 ⟨h1, h2, fun a ha b hb e => ho b hb (e ▸ hq a ha)⟩

/-- j = 3: outside path o1 o2 o3, Hamilton Q-path from N_Q(o1) to N_Q(o3) -/
theorem close3 (hsc : SC G C) (hQ : Q.card = 5) (M : Finset (Sym2 V)) (hM : Miss C Q M) (o1 o2 o3 : V)
    (hO : [o3, o2, o1].Nodup) (hoQ : ∀ v ∈ [o3, o2, o1], v ∉ Q) (h12 : G.Adj o1 o2) (h23 : G.Adj o2 o3)
    (h1 : 3 ≤ (NQ G Q o1).card) (h3 : 3 ≤ (NQ G Q o3).card) : cycleGraph 8 ⊑ G := by
  obtain ⟨v0, v1, v2, v3, v4, hv0, hv4, hq1, hq2, hq3, hnd, a01, a12, a23, a34⟩ :=
    lq_ham C Q hQ M hM (NQ G Q o1) (NQ G Q o3) (Finset.filter_subset _ _) (Finset.filter_subset _ _) h1 h3
  have hv0' := Finset.mem_filter.1 hv0; have hv4' := Finset.mem_filter.1 hv4
  have hall := nodupQO Q [v0, v1, v2, v3, v4] [o3, o2, o1] hnd hO (by
    intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact hv0'.1
    · exact hq1
    · exact hq2
    · exact hq3
    · exact hv4'.1) hoQ
  exact c8_list G v0 v1 v2 v3 v4 o3 o2 o1 hall (hsc.1 a01) (hsc.1 a12) (hsc.1 a23) (hsc.1 a34) hv4'.2.symm
    h23.symm h12.symm hv0'.2

/-- j = 4: outside path o1 … o4, 4-vertex Q-path p … p′, p ∈ N(o1), p′ ∈ N(o4) -/
theorem close4 (hsc : SC G C) (hQ : Q.card = 5) (M : Finset (Sym2 V)) (hM : Miss C Q M) (o1 o2 o3 o4 : V)
    (hO : [o4, o3, o2, o1].Nodup) (hoQ : ∀ v ∈ [o4, o3, o2, o1], v ∉ Q) (h12 : G.Adj o1 o2) (h23 : G.Adj o2 o3)
    (h34 : G.Adj o3 o4) (p q : V) (hp : p ∈ Q) (hq : q ∈ Q) (hpq : p ≠ q) (hp1 : G.Adj o1 p) (hq4 : G.Adj o4 q) :
    cycleGraph 8 ⊑ G := by
  obtain ⟨a, ha, b, hb, hap, haq, hbp, hbq, hab, e1, e2, e3⟩ := lq_p4 C Q hQ M hM p q hp hq hpq
  have hnd : [p, a, b, q].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
      not_false_eq_true]
    exact ⟨⟨Ne.symm hap, Ne.symm hbp, hpq⟩, ⟨hab, haq⟩, hbq⟩
  have hall := nodupQO Q [p, a, b, q] [o4, o3, o2, o1] hnd hO (by
    intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact hp
    · exact ha
    · exact hb
    · exact hq) hoQ
  exact c8_list G p a b q o4 o3 o2 o1 hall (hsc.1 e1) (hsc.1 e2) (hsc.1 e3) hq4.symm h34.symm h23.symm h12.symm hp1

/-- j = 5: outside path o1 … o5, 3-vertex Q-path p m p′, p ∈ N(o1), p′ ∈ N(o5) -/
theorem close5 (hsc : SC G C) (hQ : Q.card = 5) (M : Finset (Sym2 V)) (hM : Miss C Q M) (o1 o2 o3 o4 o5 : V)
    (hO : [o5, o4, o3, o2, o1].Nodup) (hoQ : ∀ v ∈ [o5, o4, o3, o2, o1], v ∉ Q) (h12 : G.Adj o1 o2)
    (h23 : G.Adj o2 o3) (h34 : G.Adj o3 o4) (h45 : G.Adj o4 o5) (p q : V) (hp : p ∈ Q) (hq : q ∈ Q) (hpq : p ≠ q)
    (hp1 : G.Adj o1 p) (hq5 : G.Adj o5 q) : cycleGraph 8 ⊑ G := by
  obtain ⟨m, hm, hmp, hmq, e1, e2⟩ := lq_p3 C Q hQ M hM p q hp hq hpq
  have hnd : [p, m, q].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
      not_false_eq_true]
    exact ⟨⟨Ne.symm hmp, hpq⟩, hmq⟩
  have hall := nodupQO Q [p, m, q] [o5, o4, o3, o2, o1] hnd hO (by
    intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact hp
    · exact hm
    · exact hq) hoQ
  exact c8_list G p m q o5 o4 o3 o2 o1 hall (hsc.1 e1) (hsc.1 e2) hq5.symm h45.symm h34.symm h23.symm h12.symm hp1

theorem exists_ne_of_card (s : Finset V) (h : 2 ≤ s.card) (p : V) : ∃ q ∈ s, q ≠ p := by
  by_contra hc
  push Not at hc
  have : s ⊆ {p} := fun q hq => Finset.mem_singleton.2 (hc q hq)
  have := Finset.card_le_card this
  simp at this
  omega

theorem union_empty_card (A B : Finset V) (hB : ¬ B.Nonempty) (h : 3 ≤ (A ∪ B).card) : 3 ≤ A.card := by
  rw [Finset.not_nonempty_iff_eq_empty] at hB
  simpa [hB] using h

theorem h3z_gen (A B : Finset V) : 3 ≤ (A ∪ B).card → 3 ≤ A.card ∨ B.Nonempty := by
  intro h
  by_cases hB : B.Nonempty
  · exact Or.inr hB
  · exact Or.inl (union_empty_card A B hB h)

/-- N_Q(x) large, z has a C-neighbour c outside Q (c ∉ {x,y,z}) -/
theorem caseA2 (hsc : SC G C) (hQ : Q.card = 5) (M : Finset (Sym2 V)) (hM : Miss C Q M) (x y z c : V)
    (hxQ : x ∉ Q) (hyQ : y ∉ Q) (hzQ : z ∉ Q) (hcQ : c ∉ Q) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hcx : c ≠ x) (hcy : c ≠ y) (hcz : c ≠ z) (axy : G.Adj x y) (ayz : G.Adj y z)
    (hzc : C.Adj z c) (h3 : 3 ≤ (NQ G Q x).card) :
    cycleGraph 8 ⊑ G := by
  by_cases hc0 : (NQ G Q c).Nonempty
  · obtain ⟨q, hq⟩ := hc0
    have hq' := Finset.mem_filter.1 hq
    obtain ⟨p, hp, hpq⟩ := exists_ne_of_card (NQ G Q x) (by omega) q
    have hp' := Finset.mem_filter.1 hp
    refine close4 G C Q hsc hQ M hM x y z c ?_ ?_ axy ayz (hsc.1 hzc) p q hp'.1 hq'.1 hpq hp'.2 hq'.2
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
        not_false_eq_true]
      exact ⟨⟨hcz, hcy, hcx⟩, ⟨Ne.symm hyz, Ne.symm hxz⟩, Ne.symm hxy⟩
    · intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> assumption
  · have hcov := cover3 G C Q hsc hQ M hM z c hzc hzQ hcQ
    have hz : 3 ≤ (NQ G Q z).card := by
      rcases h3z_gen _ _ hcov with h | h
      · exact h
      · exact absurd h hc0
    refine close3 G C Q hsc hQ M hM x y z ?_ ?_ axy ayz h3 hz
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
        not_false_eq_true]
      exact ⟨⟨Ne.symm hyz, Ne.symm hxz⟩, Ne.symm hxy⟩
    · intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl <;> assumption


theorem cnt3 (hsc : SC G C) (W Cx : Finset V) (x : V) (hCx : ∀ w ∈ Cx, C.Adj x w ∧ (w ∈ Q ∨ w ∈ W))
    (h3 : 3 ≤ Cx.card) : 3 ≤ (NQ G Q x).card + (Cx.filter (· ∈ W)).card := by
  have h1 : Cx ⊆ NQ G Q x ∪ Cx.filter (· ∈ W) := by
    intro w hw
    rcases (hCx w hw).2 with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h, hsc.1 (hCx w hw).1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hw, h⟩)
  have := Finset.card_le_card h1
  have := Finset.card_union_le (NQ G Q x) (Cx.filter (· ∈ W))
  omega

/-- **Lemma Q** (Δ-free; K4D11 §9 / PROOF_K4D10 §V). -/
theorem lemmaQ (hsc : SC G C) (hQ : Q.card = 5) (M : Finset (Sym2 V)) (hM : Miss C Q M)
    (W : Finset V) (hQW : Disjoint Q W) (x y z : V) (hxQ : x ∉ Q) (hyQ : y ∉ Q) (hzQ : z ∉ Q)
    (hxW : x ∉ W) (hyW : y ∉ W) (hzW : z ∉ W) (axy : G.Adj x y) (ayz : G.Adj y z) (hxz : x ≠ z)
    (Cx Cz : Finset V) (hCx : ∀ w ∈ Cx, C.Adj x w ∧ (w ∈ Q ∨ w ∈ W)) (h3x : 3 ≤ Cx.card)
    (hCz : ∀ w ∈ Cz, C.Adj z w ∧ (w ∈ Q ∨ w ∈ W)) (h3z : 3 ≤ Cz.card) : cycleGraph 8 ⊑ G := by
  have hxy : x ≠ y := axy.ne
  have hyz : y ≠ z := ayz.ne
  have cx := cnt3 G C Q hsc W Cx x hCx h3x
  have cz := cnt3 G C Q hsc W Cz z hCz h3z
  -- facts about W-vertices
  have wf : ∀ w ∈ W, w ∉ Q ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z := by
    intro w hw
    refine ⟨Finset.disjoint_right.1 hQW hw, ?_, ?_, ?_⟩ <;> rintro rfl <;> contradiction
  have wx : ∀ w ∈ Cx.filter (· ∈ W), w ∈ W ∧ C.Adj x w := fun w hw =>
    ⟨(Finset.mem_filter.1 hw).2, (hCx w (Finset.mem_filter.1 hw).1).1⟩
  have wz : ∀ w ∈ Cz.filter (· ∈ W), w ∈ W ∧ C.Adj z w := fun w hw =>
    ⟨(Finset.mem_filter.1 hw).2, (hCz w (Finset.mem_filter.1 hw).1).1⟩
  by_cases hWx : (Cx.filter (· ∈ W)).Nonempty
  · obtain ⟨a, ha⟩ := hWx
    obtain ⟨haW, hxa⟩ := wx a ha
    obtain ⟨haQ, hax, hay, haz⟩ := wf a haW
    by_cases hWz : (Cz.filter (· ∈ W)).Nonempty
    · by_cases hne : ∃ a ∈ Cx.filter (· ∈ W), ∃ c ∈ Cz.filter (· ∈ W), a ≠ c
      · clear ha haW hxa haQ hax hay haz a
        obtain ⟨a, ha, c, hc, hac⟩ := hne
        obtain ⟨haW, hxa⟩ := wx a ha
        obtain ⟨haQ, hax, hay, haz⟩ := wf a haW
        obtain ⟨hcW, hzc⟩ := wz c hc
        obtain ⟨hcQ, hcx, hcy, hcz⟩ := wf c hcW
        by_cases ha0 : (NQ G Q a).Nonempty
        · by_cases hc0 : (NQ G Q c).Nonempty
          · by_cases hpp : ∃ p ∈ NQ G Q a, ∃ q ∈ NQ G Q c, p ≠ q
            · obtain ⟨p, hp, q, hq, hpq⟩ := hpp
              have hp' := Finset.mem_filter.1 hp; have hq' := Finset.mem_filter.1 hq
              refine close5 G C Q hsc hQ M hM a x y z c ?_ ?_ (hsc.1 hxa).symm axy ayz (hsc.1 hzc) p q hp'.1 hq'.1
                hpq hp'.2 hq'.2
              · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
                  and_true, not_false_eq_true]
                exact ⟨⟨hcz, hcy, hcx, Ne.symm hac⟩, ⟨Ne.symm hyz, Ne.symm hxz, Ne.symm haz⟩,
                  ⟨Ne.symm hxy, Ne.symm hay⟩, Ne.symm hax⟩
              · intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption
            · push Not at hpp
              obtain ⟨p, hp⟩ := ha0
              have hsub : NQ G Q c ⊆ {p} := fun q hq => Finset.mem_singleton.2 (hpp p hp q hq).symm
              have hcov := cover3 G C Q hsc hQ M hM z c hzc hzQ hcQ
              have hz2 : 2 ≤ (NQ G Q z).card := by
                have := Finset.card_union_le (NQ G Q z) (NQ G Q c)
                have := Finset.card_le_card hsub
                simp at this
                omega
              obtain ⟨q, hq, hqp⟩ := exists_ne_of_card (NQ G Q z) hz2 p
              have hp' := Finset.mem_filter.1 hp; have hq' := Finset.mem_filter.1 hq
              refine close4 G C Q hsc hQ M hM a x y z ?_ ?_ (hsc.1 hxa).symm axy ayz p q hp'.1 hq'.1
                (Ne.symm hqp) hp'.2 hq'.2
              · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
                  and_true, not_false_eq_true]
                exact ⟨⟨Ne.symm hyz, Ne.symm hxz, Ne.symm haz⟩, ⟨Ne.symm hxy, Ne.symm hay⟩, Ne.symm hax⟩
              · intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl | rfl | rfl <;> assumption
          · have hz := union_empty_card _ _ hc0 (cover3 G C Q hsc hQ M hM z c hzc hzQ hcQ)
            exact caseA2 G C Q hsc hQ M hM z y x a hzQ hyQ hxQ haQ (Ne.symm hyz) (Ne.symm hxy) (Ne.symm hxz)
              haz hay hax ayz.symm axy.symm hxa hz
        · have hx := union_empty_card _ _ ha0 (cover3 G C Q hsc hQ M hM x a hxa hxQ haQ)
          exact caseA2 G C Q hsc hQ M hM x y z c hxQ hyQ hzQ hcQ hxy hyz hxz hcx hcy hcz axy ayz hzc hx
      · -- all W-neighbours of x and z coincide: a single vertex a
        push Not at hne
        have hsx : Cx.filter (· ∈ W) ⊆ {a} := fun w hw => Finset.mem_singleton.2 (by
          obtain ⟨c, hc⟩ := hWz
          rw [hne w hw c hc, ← hne a ha c hc])
        have hsz : Cz.filter (· ∈ W) ⊆ {a} := fun w hw => Finset.mem_singleton.2 (hne a ha w hw).symm
        have hza : C.Adj z a := by
          obtain ⟨c, hc⟩ := hWz
          have := hne a ha c hc
          subst this
          exact (wz a hc).2
        have c1 := Finset.card_le_card hsx; have c2 := Finset.card_le_card hsz
        simp only [Finset.card_singleton] at c1 c2
        by_cases ha0 : (NQ G Q a).Nonempty
        · obtain ⟨p, hp⟩ := ha0
          obtain ⟨q, hq, hqp⟩ := exists_ne_of_card (NQ G Q z) (by omega) p
          have hp' := Finset.mem_filter.1 hp; have hq' := Finset.mem_filter.1 hq
          refine close4 G C Q hsc hQ M hM a x y z ?_ ?_ (hsc.1 hxa).symm axy ayz p q hp'.1 hq'.1
            (Ne.symm hqp) hp'.2 hq'.2
          · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
              and_true, not_false_eq_true]
            exact ⟨⟨Ne.symm hyz, Ne.symm hxz, Ne.symm haz⟩, ⟨Ne.symm hxy, Ne.symm hay⟩, Ne.symm hax⟩
          · intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl | rfl <;> assumption
        · have hx := union_empty_card _ _ ha0 (cover3 G C Q hsc hQ M hM x a hxa hxQ haQ)
          have hz := union_empty_card _ _ ha0 (cover3 G C Q hsc hQ M hM z a hza hzQ haQ)
          refine close3 G C Q hsc hQ M hM x y z ?_ ?_ axy ayz hx hz
          · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
              and_true, not_false_eq_true]
            exact ⟨⟨Ne.symm hyz, Ne.symm hxz⟩, Ne.symm hxy⟩
          · intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl <;> assumption
    · rw [Finset.not_nonempty_iff_eq_empty] at hWz
      rw [hWz, Finset.card_empty] at cz
      exact caseA2 G C Q hsc hQ M hM z y x a hzQ hyQ hxQ haQ (Ne.symm hyz) (Ne.symm hxy) (Ne.symm hxz)
        haz hay hax ayz.symm axy.symm hxa (by omega)
  · rw [Finset.not_nonempty_iff_eq_empty] at hWx
    rw [hWx, Finset.card_empty] at cx
    by_cases hWz : (Cz.filter (· ∈ W)).Nonempty
    · obtain ⟨c, hc⟩ := hWz
      obtain ⟨hcW, hzc⟩ := wz c hc
      obtain ⟨hcQ, hcx, hcy, hcz⟩ := wf c hcW
      exact caseA2 G C Q hsc hQ M hM x y z c hxQ hyQ hzQ hcQ hxy hyz hxz hcx hcy hcz axy ayz hzc (by omega)
    · rw [Finset.not_nonempty_iff_eq_empty] at hWz
      rw [hWz, Finset.card_empty] at cz
      refine close3 G C Q hsc hQ M hM x y z ?_ ?_ axy ayz (by omega) (by omega)
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
          and_true, not_false_eq_true]
        exact ⟨⟨Ne.symm hyz, Ne.symm hxz⟩, Ne.symm hxy⟩
      · intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl <;> assumption

end K4D10M.LQ
end
