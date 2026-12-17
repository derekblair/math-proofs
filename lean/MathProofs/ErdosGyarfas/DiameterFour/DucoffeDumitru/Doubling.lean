import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Basic

/-!
# Ducoffe–Dumitru Section 3.2–3.3: the doubling reduction and dyadic subdivisions (PR #140)

Formalizes Sections 3.2 and 3.3 of Ducoffe–Dumitru,
*Towards a more structured search for Erdős–Gyárfás counter-examples*, arXiv:2609.28594v1:

* `doublingGraph`: the simple graph `M` on `H = highVerts G` whose edges record `L₂`-vertices;
* **Lemma 3.5** (`lowVertsOf_two_unique`, `card_lowVertsOf_two_eq_card_edges`,
  `doublingGraph_no_dyadic_cycle`, `doublingGraph_two_degenerate`, `card_lowVertsOf_two_le`,
  `lowVertsOf_two_eq_empty_of_high_le_one`): `M` is simple, dyadic-cycle-free, and
  `2`-degenerate, giving `|L₂| ≤ 2h - 3` for `h ≥ 2` and `L₂ = ∅` for `h ≤ 1`; plus the
  `C₄`-free corollary `card_lowVertsOf_two_le_four_of_high_eq_four` (`h = 4 ⇒ |L₂| ≤ 4`);
* **Corollary 3.6** (`lowVerts_ne_lowVertsOf_two`): `L ≠ L₂`;
* **Theorem 3.7** (`three_mul_high_add_three_le`, `two_mul_card_add_three_le_three_mul_low`):
  `|L| ≥ 2n / 3 + 1` (equivalently `3h + 3 ≤ n`);
* **Theorem 3.8** (`no_dyadic_subdivision`): a minimal counterexample contains no
  `2^j`-subdivision (`j ≥ 1`) of any finite multigraph of minimum degree at least three.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru

open SimpleGraph Finset

universe u v

/-! ### Lemma 3.5: the doubling graph `M` on `H` -/

section Doubling

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Lemma 3.5(1) (simplicity of `M`).** In a minimal counterexample (in fact, any `C₄`-free
graph), at most one vertex of `L₂` is adjacent to any given pair of distinct vertices in `H`. -/
theorem IsMinCounterexample.lowVertsOf_two_unique (hG : IsMinCounterexample G)
    {u v x y : V} (hxy : x ≠ y)
    (hux : G.Adj u x) (huy : G.Adj u y) (hvx : G.Adj v x) (hvy : G.Adj v y) : u = v := by
  by_contra huv
  exact hG.no_dyadic
    (hasCycleOfLength_four hux.symm huy hvy.symm hvx hxy huv).hasDyadicCycle_of_four

/-- If `v ∈ L₂` is adjacent to distinct `x, y ∈ H`, then `{u | G.Adj v u ∧ 4 ≤ G.degree u} = {x, y}`. -/
theorem highNbrs_eq_pair [DecidableEq V] {v x y : V} (hv : v ∈ lowVertsOf G 2)
    (hx : x ∈ highVerts G) (hy : y ∈ highVerts G) (hxy : x ≠ y)
    (hvx : G.Adj v x) (hvy : G.Adj v y) :
    (Finset.univ.filter fun u => G.Adj v u ∧ 4 ≤ G.degree u) = {x, y} := by
  have hsub : ({x, y} : Finset V) ⊆ Finset.univ.filter fun u => G.Adj v u ∧ 4 ≤ G.degree u := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvx, mem_highVerts.mp hx⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvy, mem_highVerts.mp hy⟩
  symm
  exact Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_pair hxy, (mem_lowVertsOf.mp hv).2])

/-- The **doubling graph** `M` on `H = highVerts G` (Ducoffe–Dumitru Lemma 3.5): two distinct
vertices `x, y ∈ H` are adjacent in `M` iff they share a common neighbour in `L₂`. -/
def doublingGraph (G : SimpleGraph V) [DecidableRel G.Adj] : SimpleGraph (highVerts G) where
  Adj x y := x ≠ y ∧ ∃ v ∈ lowVertsOf G 2, G.Adj v x.1 ∧ G.Adj v y.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, let ⟨v, hv, hx, hy⟩ := h.2; ⟨v, hv, hy, hx⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecidableRelDoublingGraph [DecidableEq V] : DecidableRel (doublingGraph G).Adj :=
  fun x y =>
    show Decidable (x ≠ y ∧ ∃ v ∈ lowVertsOf G 2, G.Adj v x.1 ∧ G.Adj v y.1) from inferInstance

/-- The number of edges of `doublingGraph G` equals `|L₂|`. -/
theorem IsMinCounterexample.card_lowVertsOf_two_eq_card_edges [DecidableEq V]
    (hG : IsMinCounterexample G) :
    #(lowVertsOf G 2) = #(doublingGraph G).edgeFinset := by
  have hpair : ∀ v ∈ lowVertsOf G 2,
      ∃ x y : highVerts G, x ≠ y ∧ G.Adj v x.1 ∧ G.Adj v y.1 := by
    intro v hv
    obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp (mem_lowVertsOf.mp hv).2
    have ha : a ∈ Finset.univ.filter fun u => G.Adj v u ∧ 4 ≤ G.degree u := by rw [heq]; simp
    have hb : b ∈ Finset.univ.filter fun u => G.Adj v u ∧ 4 ≤ G.degree u := by rw [heq]; simp
    rw [Finset.mem_filter] at ha hb
    exact ⟨⟨a, mem_highVerts.mpr ha.2.2⟩, ⟨b, mem_highVerts.mpr hb.2.2⟩,
      fun h => hab (congrArg Subtype.val h), ha.2.1, hb.2.1⟩
  choose xof yof hxy hax hay using hpair
  refine Finset.card_bij (fun v hv => s(xof v hv, yof v hv)) ?_ ?_ ?_
  · intro v hv
    rw [SimpleGraph.mem_edgeFinset]
    exact ⟨hxy v hv, v, hv, hax v hv, hay v hv⟩
  · intro u hu v hv heq
    rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · have hvx : G.Adj v (xof u hu).1 := by rw [hx]; exact hax v hv
      have hvy : G.Adj v (yof u hu).1 := by rw [hy]; exact hay v hv
      exact hG.lowVertsOf_two_unique (fun h => hxy u hu (Subtype.ext h))
        (hax u hu) (hay u hu) hvx hvy
    · have hvx : G.Adj v (xof u hu).1 := by rw [hx]; exact hay v hv
      have hvy : G.Adj v (yof u hu).1 := by rw [hy]; exact hax v hv
      exact hG.lowVertsOf_two_unique (fun h => hxy u hu (Subtype.ext h))
        (hax u hu) (hay u hu) hvx hvy
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨hab, v, hv, hva, hvb⟩ := (doublingGraph G).mem_edgeFinset.mp he
      refine ⟨v, hv, ?_⟩
      have hset1 := highNbrs_eq_pair hv (xof v hv).2 (yof v hv).2
        (fun h => hxy v hv (Subtype.ext h)) (hax v hv) (hay v hv)
      have hset2 := highNbrs_eq_pair hv a.2 b.2
        (fun h => hab (Subtype.ext h)) hva hvb
      have heq : ({(xof v hv).1, (yof v hv).1} : Finset V) = {a.1, b.1} :=
        hset1.symm.trans hset2
      have h1 : (xof v hv).1 ∈ ({a.1, b.1} : Finset V) := by rw [← heq]; simp
      have h2 : (yof v hv).1 ∈ ({a.1, b.1} : Finset V) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exfalso; exact hxy v hv (Subtype.ext (h1.trans h2.symm))
      · rw [show xof v hv = a from Subtype.ext h1, show yof v hv = b from Subtype.ext h2]
      · rw [show xof v hv = b from Subtype.ext h1, show yof v hv = a from Subtype.ext h2,
          Sym2.eq_swap]
      · exfalso; exact hxy v hv (Subtype.ext (h1.trans h2.symm))

/-- Choose the unique `L₂`-vertex witnessing an edge of `doublingGraph G`. -/
private noncomputable def edgeWitness {x y : highVerts G} (h : (doublingGraph G).Adj x y) : V :=
  Classical.choose h.2

private theorem edgeWitness_spec {x y : highVerts G} (h : (doublingGraph G).Adj x y) :
    edgeWitness h ∈ lowVertsOf G 2 ∧ G.Adj (edgeWitness h) x.1 ∧ G.Adj (edgeWitness h) y.1 :=
  Classical.choose_spec h.2

/-- Two edges of `doublingGraph G` with the same `L₂` witness must be the same unordered edge. -/
private theorem sym2_eq_of_edgeWitness_eq {a b c d : highVerts G}
    (h1 : (doublingGraph G).Adj a b) (h2 : (doublingGraph G).Adj c d)
    (heq : edgeWitness h1 = edgeWitness h2) : s(a, b) = s(c, d) := by
  classical
  have s1 := edgeWitness_spec h1
  have s2 := edgeWitness_spec h2
  rw [← heq] at s2
  have hpair1 := highNbrs_eq_pair s1.1 a.2 b.2
    (fun h => h1.1 (Subtype.ext h)) s1.2.1 s1.2.2
  have hpair2 := highNbrs_eq_pair s1.1 c.2 d.2
    (fun h => h2.1 (Subtype.ext h)) s2.2.1 s2.2.2
  have hset : ({a.1, b.1} : Finset V) = {c.1, d.1} := hpair1.symm.trans hpair2
  have ha : a.1 ∈ ({c.1, d.1} : Finset V) := by rw [← hset]; simp
  have hb : b.1 ∈ ({c.1, d.1} : Finset V) := by rw [← hset]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact absurd (Subtype.ext (ha.trans hb.symm)) h1.1
  · rw [show a = c from Subtype.ext ha, show b = d from Subtype.ext hb]
  · rw [show a = d from Subtype.ext ha, show b = c from Subtype.ext hb, Sym2.eq_swap]
  · exact absurd (Subtype.ext (ha.trans hb.symm)) h1.1

/-- Lift a walk in `doublingGraph G` to a walk of twice the length in `G`, inserting the `L₂`
witness on each edge. -/
private noncomputable def liftDoublingWalk :
    ∀ {a b : highVerts G}, (doublingGraph G).Walk a b → G.Walk a.1 b.1
  | _, _, .nil => .nil
  | _, _, .cons h q =>
    let hs := edgeWitness_spec h
    .cons hs.2.1.symm (.cons hs.2.2 (liftDoublingWalk q))

private theorem liftDoublingWalk_length {a b : highVerts G} (p : (doublingGraph G).Walk a b) :
    (liftDoublingWalk p).length = 2 * p.length := by
  induction p with
  | nil => rfl
  | cons h q ih => simp [liftDoublingWalk, ih]; omega

/-- Every vertex in `(liftDoublingWalk p).support` is either a vertex of `p` (in `H`) or the
`L₂`-witness of an edge of `p`. -/
private theorem mem_liftDoublingWalk_support {a b : highVerts G} (p : (doublingGraph G).Walk a b)
    {z : V} (hz : z ∈ (liftDoublingWalk p).support) :
    (∃ x : highVerts G, x ∈ p.support ∧ z = x.1) ∨
      (∃ (x y : highVerts G) (h : (doublingGraph G).Adj x y),
        s(x, y) ∈ p.edges ∧ z = edgeWitness h) := by
  induction p with
  | nil =>
    simp only [liftDoublingWalk, Walk.support_nil, List.mem_singleton] at hz
    exact Or.inl ⟨_, by simp, hz⟩
  | @cons x y c h q ih =>
    simp only [liftDoublingWalk, Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | rfl | hz'
    · exact Or.inl ⟨x, by simp, rfl⟩
    · exact Or.inr ⟨x, y, h, by simp, rfl⟩
    · rcases ih hz' with ⟨w, hw, rfl⟩ | ⟨u, v, huv, he, rfl⟩
      · exact Or.inl ⟨w, List.mem_cons_of_mem _ hw, rfl⟩
      · exact Or.inr ⟨u, v, huv, List.mem_cons_of_mem _ he, rfl⟩

/-- Lifting a simple path in `doublingGraph G` yields a simple path in `G`. -/
private theorem liftDoublingWalk_isPath {a b : highVerts G} {p : (doublingGraph G).Walk a b}
    (hp : p.IsPath) : (liftDoublingWalk p).IsPath := by
  induction p with
  | nil => exact Walk.IsPath.nil
  | @cons x y c h q ih =>
    have hq_path : q.IsPath := hp.of_cons
    have hq_lifted : (liftDoublingWalk q).IsPath := ih hq_path
    have hx_not : x ∉ q.support := by
      have hnd := hp.support_nodup
      simp only [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    have he_not : s(x, y) ∉ q.edges := by
      have hnd := hp.edges_nodup
      simp only [Walk.edges_cons, List.nodup_cons] at hnd
      exact hnd.1
    have hw_not_q : edgeWitness h ∉ (liftDoublingWalk q).support := by
      intro hmem
      rcases mem_liftDoublingWalk_support q hmem with ⟨u, -, hu⟩ | ⟨u, v, huv, he, hweq⟩
      · have hwL : edgeWitness h ∈ lowVerts G :=
          (Finset.mem_filter.mp (edgeWitness_spec h).1).1
        rw [hu] at hwL
        exact Finset.disjoint_left.mp disjoint_lowVerts_highVerts hwL u.2
      · exact he_not (sym2_eq_of_edgeWitness_eq h huv hweq ▸ he)
    have hx_not_q : x.1 ∉ (liftDoublingWalk q).support := by
      intro hmem
      rcases mem_liftDoublingWalk_support q hmem with ⟨u, hu, hxu⟩ | ⟨u, v, huv, -, hweq⟩
      · exact hx_not (Subtype.ext hxu ▸ hu)
      · have hwL : edgeWitness huv ∈ lowVerts G :=
          (Finset.mem_filter.mp (edgeWitness_spec huv).1).1
        rw [← hweq] at hwL
        exact Finset.disjoint_left.mp disjoint_lowVerts_highVerts hwL x.2
    have hxw_ne : x.1 ≠ edgeWitness h := by
      intro heq
      have hwL : edgeWitness h ∈ lowVerts G :=
        (Finset.mem_filter.mp (edgeWitness_spec h).1).1
      rw [← heq] at hwL
      exact Finset.disjoint_left.mp disjoint_lowVerts_highVerts hwL x.2
    rw [Walk.isPath_def] at hq_lifted ⊢
    simp only [liftDoublingWalk, Walk.support_cons, List.nodup_cons, List.mem_cons, not_or]
    exact ⟨⟨hxw_ne, hx_not_q⟩, hw_not_q, hq_lifted⟩

/-- Any simple cycle of length `t` in `doublingGraph G` lifts to a simple cycle of length `2t` in
`G`. -/
theorem hasCycleOfLength_two_mul_of_doubling {t : ℕ}
    (hc : HasCycleOfLength (doublingGraph G) t) : HasCycleOfLength G (2 * t) := by
  obtain ⟨u, c, hcyc, hlen⟩ := hc
  cases c with
  | nil => exact (hcyc.ne_nil rfl).elim
  | @cons _ v _ h q =>
    have hq_path : q.IsPath := (Walk.cons_isCycle_iff q h).mp hcyc |>.1
    have he_not : s(u, v) ∉ q.edges := (Walk.cons_isCycle_iff q h).mp hcyc |>.2
    have hq_lifted : (liftDoublingWalk q).IsPath := liftDoublingWalk_isPath hq_path
    have hw_not_q : edgeWitness h ∉ (liftDoublingWalk q).support := by
      intro hmem
      rcases mem_liftDoublingWalk_support q hmem with ⟨a, -, ha⟩ | ⟨a, b, hab, he, hweq⟩
      · have hwL : edgeWitness h ∈ lowVerts G :=
          (Finset.mem_filter.mp (edgeWitness_spec h).1).1
        rw [ha] at hwL
        exact Finset.disjoint_left.mp disjoint_lowVerts_highVerts hwL a.2
      · exact he_not (sym2_eq_of_edgeWitness_eq h hab hweq ▸ he)
    refine ⟨u.1, liftDoublingWalk (.cons h q), ?_, by rw [liftDoublingWalk_length, hlen]⟩
    change (Walk.cons (edgeWitness_spec h).2.1.symm
      (Walk.cons (edgeWitness_spec h).2.2 (liftDoublingWalk q))).IsCycle
    rw [Walk.cons_isCycle_iff]
    refine ⟨?_, ?_⟩
    · rw [Walk.isPath_def] at hq_lifted ⊢
      simp only [Walk.support_cons, List.nodup_cons]
      exact ⟨hw_not_q, hq_lifted⟩
    · simp only [Walk.edges_cons, List.mem_cons, not_or]
      refine ⟨?_, ?_⟩
      · intro heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (edgeWitness_spec h).2.1.ne h1.symm
        · exact h.1 (Subtype.ext h1)
      · intro hmem
        exact hw_not_q (Walk.snd_mem_support_of_mem_edges (liftDoublingWalk q) hmem)

/-- **Lemma 3.5(2).** The doubling graph `M` contains no dyadic cycle. -/
theorem IsMinCounterexample.doublingGraph_no_dyadic_cycle (hG : IsMinCounterexample G) :
    ¬HasDyadicCycle (doublingGraph G) := by
  rintro ⟨k, hk⟩
  have h2k : HasCycleOfLength G (2 * 2 ^ k) := hasCycleOfLength_two_mul_of_doubling hk
  refine hG.no_dyadic ⟨k + 1, ?_⟩
  rwa [pow_succ']

/-- **Lemma 3.5(3).** The doubling graph `M` is `2`-degenerate. -/
theorem IsMinCounterexample.doublingGraph_two_degenerate [DecidableEq V]
    (hG : IsMinCounterexample G) :
    IsTwoDegenerate (doublingGraph G) := by
  rw [isTwoDegenerate_iff_no_min_deg_three]
  rintro ⟨S, hSne, hS3⟩
  let s : Set (highVerts G) := (S : Set (highVerts G))
  let M' : SimpleGraph s := (doublingGraph G).induce s
  have hne : Nonempty s := by obtain ⟨x, hx⟩ := hSne; exact ⟨⟨x, hx⟩⟩
  have hdeg : ∀ x : s, 3 ≤ M'.degree x := by
    intro ⟨x, hx⟩
    have hcard : M'.degree ⟨x, hx⟩ = #(S.filter ((doublingGraph G).Adj x)) := by
      rw [← M'.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
      · intro y hy
        rw [SimpleGraph.mem_neighborFinset] at hy
        exact Finset.mem_filter.mpr ⟨y.2, hy⟩
      · intro y₁ _ y₂ _ heq; exact Subtype.ext heq
      · intro y hy
        rw [Finset.mem_filter] at hy
        exact ⟨⟨y, hy.1⟩, (M'.mem_neighborFinset _ _).mpr hy.2, rfl⟩
    rw [hcard]
    exact hS3 x hx
  have hno : ¬HasDyadicCycle M' :=
    not_hasDyadicCycle_induce hG.doublingGraph_no_dyadic_cycle s
  have hlt : Fintype.card s < Fintype.card V := by
    have h1 : Fintype.card s ≤ #(highVerts G) := by
      have hcs : Fintype.card s = #S := Fintype.card_coe S
      rw [hcs]
      calc #S ≤ #(Finset.univ : Finset (highVerts G)) := Finset.card_le_univ S
        _ = #(highVerts G) := by simp
    have h2 := card_lowVerts_add_highVerts hG.min_deg
    have h3 : 0 < #(lowVerts G) := Finset.card_pos.mpr hG.exists_low_vertex
    omega
  exact hG.not_counterexample_of_card_lt hlt ⟨hne, hdeg, hno⟩

/-- **Lemma 3.5 (cardinality bound for `h ≤ 1`).** If `|H| ≤ 1`, then `L₂ = ∅`. -/
theorem IsMinCounterexample.lowVertsOf_two_eq_empty_of_high_le_one (_hG : IsMinCounterexample G)
    (hh : #(highVerts G) ≤ 1) : lowVertsOf G 2 = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro v hv
  have hcard : #(Finset.univ.filter fun u => G.Adj v u ∧ 4 ≤ G.degree u) = 2 :=
    (mem_lowVertsOf.mp hv).2
  have hsub : (Finset.univ.filter fun u => G.Adj v u ∧ 4 ≤ G.degree u) ⊆ highVerts G := by
    intro u hu
    exact mem_highVerts.mpr (Finset.mem_filter.mp hu).2.2
  have hle := Finset.card_le_card hsub
  omega

/-- **Lemma 3.5 (cardinality bound for `h ≥ 2`).** If `|H| ≥ 2`, then `|L₂| ≤ 2|H| - 3`. -/
theorem IsMinCounterexample.card_lowVertsOf_two_le (hG : IsMinCounterexample G)
    (hh : 2 ≤ #(highVerts G)) : #(lowVertsOf G 2) ≤ 2 * #(highVerts G) - 3 := by
  classical
  rw [hG.card_lowVertsOf_two_eq_card_edges]
  exact edges_le_two_mul_sub_three_of_two_degenerate (Fintype.card_coe (highVerts G)) hh
    hG.doublingGraph_two_degenerate

/-- Any simple graph on `Fin 4` with at least `5` edges contains a `C₄`. -/
private theorem hasCycleOfLength_four_of_fin4 {M : SimpleGraph (Fin 4)} [DecidableRel M.Adj]
    (he : 5 ≤ #M.edgeFinset) : HasCycleOfLength M 4 := by
  have hsum : ∑ v : Fin 4, M.degree v = 2 * #M.edgeFinset := M.sum_degrees_eq_twice_card_edges
  have h10 : 10 ≤ ∑ v : Fin 4, M.degree v := by omega
  -- Count the 6 unordered pairs via the 3 complementary perfect matchings
  let ind (a b : Fin 4) : ℕ := if M.Adj a b then 1 else 0
  have hdeg : ∀ a : Fin 4, M.degree a = ∑ b : Fin 4, ind a b := fun a => by
    rw [← M.card_neighborFinset_eq_degree]
    have : M.neighborFinset a = Finset.univ.filter (M.Adj a) := by
      ext b; simp [SimpleGraph.mem_neighborFinset]
    rw [this, Finset.card_filter]
  have huniv4 : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  have hsum4 : ∀ f : Fin 4 → ℕ, ∑ x : Fin 4, f x = f 0 + f 1 + f 2 + f 3 := fun f => by
    rw [huniv4, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    omega
  simp only [hdeg, hsum4] at h10
  have hsym : ∀ a b : Fin 4, ind a b = ind b a := fun a b => by
    simp only [ind, M.adj_comm]
  have hdiag : ∀ a : Fin 4, ind a a = 0 := fun a => by simp [ind]
  rw [hdiag 0, hdiag 1, hdiag 2, hdiag 3,
    hsym 1 0, hsym 2 0, hsym 3 0, hsym 2 1, hsym 3 1, hsym 3 2] at h10
  have h6 : 5 ≤ ind 0 1 + ind 2 3 + (ind 0 2 + ind 1 3) + (ind 0 3 + ind 1 2) := by omega
  have hb : ∀ a b : Fin 4, ind a b ≤ 1 := fun a b => by dsimp [ind]; split_ifs <;> omega
  have h01 := hb 0 1; have h23 := hb 2 3; have h02 := hb 0 2
  have h13 := hb 1 3; have h03 := hb 0 3; have h12 := hb 1 2
  have toAdj : ∀ {a b : Fin 4}, ind a b = 1 → M.Adj a b := fun {a b} h => by
    dsimp [ind] at h
    by_cases hadj : M.Adj a b
    · exact hadj
    · simp [hadj] at h
  by_cases m1 : ind 0 1 + ind 2 3 = 2
  · by_cases m2 : ind 0 2 + ind 1 3 = 2
    · exact hasCycleOfLength_four (toAdj (by omega : ind 0 1 = 1)) (toAdj (by omega : ind 1 3 = 1))
        (toAdj (by omega : ind 2 3 = 1)).symm (toAdj (by omega : ind 0 2 = 1)).symm
        (by decide) (by decide)
    · exact hasCycleOfLength_four (toAdj (by omega : ind 0 1 = 1)) (toAdj (by omega : ind 1 2 = 1))
        (toAdj (by omega : ind 2 3 = 1)) (toAdj (by omega : ind 0 3 = 1)).symm
        (by decide) (by decide)
  · exact hasCycleOfLength_four (toAdj (by omega : ind 0 2 = 1)) (toAdj (by omega : ind 1 2 = 1)).symm
      (toAdj (by omega : ind 1 3 = 1)) (toAdj (by omega : ind 0 3 = 1)).symm
      (by decide) (by decide)

/-- **Bonus `h = 4` sharpening of Lemma 3.5.** Because `doublingGraph G` is `C₄`-free and any
simple graph on `4` vertices with `≥ 5` edges contains a `C₄`, when `|H| = 4` we have
`|L₂| ≤ 4` (improving the `2h - 3 = 5` bound by `1`). -/
theorem IsMinCounterexample.card_lowVertsOf_two_le_four_of_high_eq_four
    (hG : IsMinCounterexample G) (hh : #(highVerts G) = 4) : #(lowVertsOf G 2) ≤ 4 := by
  classical
  rw [hG.card_lowVertsOf_two_eq_card_edges]
  by_contra hgt
  have h5 : 5 ≤ #(doublingGraph G).edgeFinset := by omega
  have hcard : Fintype.card (highVerts G) = 4 := by rw [Fintype.card_coe, hh]
  let e : Fin 4 ≃ highVerts G := (Fintype.equivFinOfCardEq hcard).symm
  let M' : SimpleGraph (Fin 4) := (doublingGraph G).comap e
  have iso : M' ≃g doublingGraph G := comapIso (doublingGraph G) e
  have hedges : #M'.edgeFinset = #(doublingGraph G).edgeFinset := by
    have : Fintype.card M'.edgeSet = Fintype.card (doublingGraph G).edgeSet :=
      Fintype.card_congr iso.mapEdgeSet
    simpa only [← Set.toFinset_card, SimpleGraph.edgeFinset] using this
  have hc4 : HasCycleOfLength M' 4 := hasCycleOfLength_four_of_fin4 (by omega)
  exact hG.doublingGraph_no_dyadic_cycle
    ((hasCycleOfLength_iff_of_iso iso).mp hc4).hasDyadicCycle_of_four

/-! ### Corollary 3.6 and Theorem 3.7 -/

/-- **Corollary 3.6** (Ducoffe–Dumitru, arXiv:2609.28594v1). In a minimal counterexample,
`L ≠ L₂`. -/
theorem IsMinCounterexample.lowVerts_ne_lowVertsOf_two (hG : IsMinCounterexample G) :
    lowVerts G ≠ lowVertsOf G 2 := by
  classical
  intro heq
  by_cases hH : (highVerts G).Nonempty
  · have hM2 := hG.doublingGraph_two_degenerate
    have hU : (Finset.univ : Finset (highVerts G)).Nonempty := by
      obtain ⟨x, hx⟩ := hH; exact ⟨⟨x, hx⟩, Finset.mem_univ _⟩
    obtain ⟨x, -, hxle⟩ := hM2 Finset.univ hU
    have hfour := hG.four_le_card_low_nbrs_of_high x.2
    let Sx : Finset V := Finset.univ.filter fun v => G.Adj x.1 v ∧ G.degree v = 3
    have hother : ∀ v ∈ Sx, ∃ y : highVerts G, y ≠ x ∧ G.Adj v y.1 := by
      intro v hv
      have hv1 := (Finset.mem_filter.mp hv).2
      have hvL2 : v ∈ lowVertsOf G 2 := heq ▸ mem_lowVerts.mpr hv1.2
      have hcard := (mem_lowVertsOf.mp hvL2).2
      let Hnbrs : Finset V := Finset.univ.filter fun u => G.Adj v u ∧ 4 ≤ G.degree u
      have hxmem : x.1 ∈ Hnbrs :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1.1.symm, mem_highVerts.mp x.2⟩
      have hpos : 0 < #(Hnbrs.erase x.1) := by
        rw [Finset.card_erase_of_mem hxmem]
        have hHcard : #Hnbrs = 2 := hcard
        omega
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_erase] at hy
      have hy2 := (Finset.mem_filter.mp hy.2).2
      exact ⟨⟨y, mem_highVerts.mpr hy2.2⟩, fun h => hy.1 (congrArg Subtype.val h), hy2.1⟩
    choose yof hyne hyadj using hother
    have hcard_le : #Sx ≤ #(Finset.univ.filter ((doublingGraph G).Adj x)) := by
      refine Finset.card_le_card_of_injOn
        (fun v => if hv : v ∈ Sx then yof v hv else x) ?_ ?_
      · intro v hv
        simp only [Finset.mem_coe] at hv
        simp only [Finset.mem_coe, hv, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
        have hv1 := (Finset.mem_filter.mp hv).2
        exact ⟨(hyne v hv).symm, v, heq ▸ mem_lowVerts.mpr hv1.2, hv1.1.symm, hyadj v hv⟩
      · intro u hu v hv heqy
        simp only [Finset.mem_coe] at hu hv
        simp only [hu, hv, ↓reduceDIte] at heqy
        have hux : G.Adj u x.1 := (Finset.mem_filter.mp hu).2.1.symm
        have hvx : G.Adj v x.1 := (Finset.mem_filter.mp hv).2.1.symm
        exact hG.lowVertsOf_two_unique (fun h => hyne u hu (Subtype.ext h.symm))
          hux (hyadj u hu) hvx (heqy ▸ hyadj v hv)
    change 4 ≤ #Sx at hfour
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hH
    have hL2 : lowVertsOf G 2 = ∅ := hG.lowVertsOf_two_eq_empty_of_high_le_one (by rw [hH]; simp)
    rw [hL2] at heq
    obtain ⟨v, hv⟩ := hG.exists_low_vertex
    rw [heq] at hv
    exact Finset.notMem_empty v hv

/-- **Theorem 3.7** (Ducoffe–Dumitru, arXiv:2609.28594v1). In every minimal counterexample of
order `n`, `3 * |H| + 3 ≤ n` (equivalently `|H| ≤ n/3 - 1` and `|L| ≥ 2n/3 + 1`). -/
theorem IsMinCounterexample.three_mul_high_add_three_le (hG : IsMinCounterexample G) :
    3 * #(highVerts G) + 3 ≤ Fintype.card V := by
  classical
  have h4 := hG.four_le_card
  have hsum := card_lowVerts_add_highVerts hG.min_deg
  by_cases hh0 : #(highVerts G) = 0
  · omega
  · by_cases hh1 : #(highVerts G) = 1
    · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hh1
      have huH : u ∈ highVerts G := by rw [hu]; exact Finset.mem_singleton_self u
      have hdu : 4 ≤ G.degree u := mem_highVerts.mp huH
      have h5 : 5 ≤ Fintype.card V := by have := G.degree_lt_card_verts u; omega
      by_cases hn5 : Fintype.card V = 5
      · exfalso
        have hdu4 : G.degree u = 4 := by have := G.degree_lt_card_verts u; omega
        have hL4 : #(lowVerts G) = 4 := by omega
        have hNuL : G.neighborFinset u = lowVerts G := by
          refine Finset.eq_of_subset_of_card_le ?_ (by rw [G.card_neighborFinset_eq_degree]; omega)
          intro v hv
          exact hG.adj_high_mem_low huH ((G.mem_neighborFinset _ _).mp hv)
        obtain ⟨a, haL⟩ := Finset.card_pos.mp (by omega : 0 < #(lowVerts G))
        have hau : G.Adj u a := (G.mem_neighborFinset _ _).mp (hNuL.symm ▸ haL)
        have ha3 : G.degree a = 3 := mem_lowVerts.mp haL
        have ha_rem : #((G.neighborFinset a).erase u) = 2 := by
          rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hau.symm),
            G.card_neighborFinset_eq_degree, ha3]
        obtain ⟨b, c, hbc, habc⟩ := Finset.card_eq_two.mp ha_rem
        have hab : G.Adj a b := by
          have : b ∈ (G.neighborFinset a).erase u := by rw [habc]; simp
          exact (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase this)
        have hac : G.Adj a c := by
          have : c ∈ (G.neighborFinset a).erase u := by rw [habc]; simp
          exact (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase this)
        have hbu : b ≠ u := by
          have : b ∈ (G.neighborFinset a).erase u := by rw [habc]; simp
          exact Finset.ne_of_mem_erase this
        have hcu : c ≠ u := by
          have : c ∈ (G.neighborFinset a).erase u := by rw [habc]; simp
          exact Finset.ne_of_mem_erase this
        have hbL : b ∈ lowVerts G := by
          by_contra h
          have hbH : b ∈ highVerts G := mem_highVerts.mpr (by
            have := hG.min_deg b; rw [mem_lowVerts] at h; omega)
          rw [hu, Finset.mem_singleton] at hbH; exact hbu hbH
        have hcL : c ∈ lowVerts G := by
          by_contra h
          have hcH : c ∈ highVerts G := mem_highVerts.mpr (by
            have := hG.min_deg c; rw [mem_lowVerts] at h; omega)
          rw [hu, Finset.mem_singleton] at hcH; exact hcu hcH
        have hub : G.Adj u b := (G.mem_neighborFinset _ _).mp (hNuL.symm ▸ hbL)
        have huc : G.Adj u c := (G.mem_neighborFinset _ _).mp (hNuL.symm ▸ hcL)
        exact hG.no_dyadic
          (hasCycleOfLength_four hub hab.symm hac huc.symm hau.ne hbc).hasDyadicCycle_of_four
      · omega
    · have hh2 : 2 ≤ #(highVerts G) := by omega
      have h1 := hG.four_mul_high_le_lowVertsOf
      have h2 := hG.card_lowVertsOf_two_le hh2
      have h3 := hG.card_lowVerts_eq_sum
      omega

/-- Equivalent form of **Theorem 3.7**: `2 * n + 3 ≤ 3 * |L|` (`|L| ≥ 2n/3 + 1`). -/
theorem IsMinCounterexample.two_mul_card_add_three_le_three_mul_low (hG : IsMinCounterexample G) :
    2 * Fintype.card V + 3 ≤ 3 * #(lowVerts G) := by
  have h1 := hG.three_mul_high_add_three_le
  have h2 := card_lowVerts_add_highVerts hG.min_deg
  omega

end Doubling

/-! ### Theorem 3.8: no `2^j`-subdivision of a multigraph with minimum degree `≥ 3` -/

section Subdivisions

variable {V : Type u} {G : SimpleGraph V}

/-- A finite multigraph with vertex set `W`, edge index set `E`, and endpoint maps `src, dst`. -/
structure FinMultigraph (W : Type v) (E : Type v) [Fintype W] [Fintype E] where
  src : E → W
  dst : E → W

/-- Incidence degree of a vertex `w` in a finite multigraph (a loop counts twice). -/
def FinMultigraph.deg {W E : Type v} [Fintype W] [Fintype E] [DecidableEq W]
    (K : FinMultigraph W E) (w : W) : ℕ :=
  #(Finset.univ.filter fun e : E => K.src e = w) +
    #(Finset.univ.filter fun e : E => K.dst e = w)

/-- Internal vertices of a walk: `support.tail.dropLast`. -/
def walkInternals {x y : V} (p : G.Walk x y) : List V :=
  p.support.tail.dropLast

/-- Explicit data of a **`t`-subdivision** of a finite multigraph `K` embedded as a subgraph of
`G`. -/
structure Subdivision (G : SimpleGraph V) {W E : Type v} [Fintype W] [Fintype E]
    (K : FinMultigraph W E) (t : ℕ) where
  emb : W ↪ V
  path : ∀ e : E, G.Walk (emb (K.src e)) (emb (K.dst e))
  len : ∀ e : E, (path e).length = t
  path_ok : ∀ e : E, K.src e ≠ K.dst e → (path e).IsPath
  loop_ok : ∀ e : E, (h : K.src e = K.dst e) → ((path e).copy rfl (congrArg emb h.symm)).IsCycle
  internals_disj_branch : ∀ (e : E) (w : W), emb w ∉ walkInternals (path e)
  internals_disj : ∀ {e₁ e₂ : E}, e₁ ≠ e₂ →
    ∀ z, z ∈ walkInternals (path e₁) → z ∉ walkInternals (path e₂)

/-- `G` contains a `t`-subdivision of the finite multigraph `K`. -/
def HasSubdivision (G : SimpleGraph V) {W E : Type v} [Fintype W] [Fintype E]
    (K : FinMultigraph W E) (t : ℕ) : Prop :=
  Nonempty (Subdivision G K t)

private theorem mem_support_of_mem_walkInternals {x y : V} (p : G.Walk x y) {z : V}
    (hz : z ∈ walkInternals p) : z ∈ p.support :=
  List.mem_of_mem_tail (List.mem_of_mem_dropLast hz)

private theorem mem_walkInternals_of_mem_support {x y : V} (p : G.Walk x y) {z : V}
    (hz : z ∈ p.support) (hzx : z ≠ x) (hzy : z ≠ y) : z ∈ walkInternals p := by
  have hcons : p.support = x :: p.support.tail := by cases p <;> rfl
  have h1 : z ∈ p.support.tail := by
    rw [hcons] at hz
    exact (List.mem_cons.mp hz).resolve_left hzx
  have hne : p.support.tail ≠ [] := by intro h; rw [h] at h1; exact List.not_mem_nil h1
  have hdrop : p.support.tail = p.support.tail.dropLast ++ [p.support.tail.getLast hne] :=
    (List.dropLast_append_getLast hne).symm
  have hlast : p.support.tail.getLast hne = y := by
    have hlast_sup : p.support.getLast (Walk.support_ne_nil p) = y := Walk.getLast_support p
    have hgt : (x :: p.support.tail).getLast (List.cons_ne_nil x _) = p.support.tail.getLast hne :=
      List.getLast_cons hne
    rw [← hgt]
    calc (x :: p.support.tail).getLast (List.cons_ne_nil x _)
        = p.support.getLast (Walk.support_ne_nil p) := by congr 1; exact hcons.symm
      _ = y := hlast_sup
  rw [hdrop, hlast, List.mem_append, List.mem_singleton] at h1
  exact h1.resolve_right hzy

private theorem list_reverse_tail_dropLast (l : List V) :
    l.reverse.tail.dropLast = l.tail.dropLast.reverse := by
  cases l with
  | nil => simp
  | cons a t =>
    induction t using List.reverseRecOn with
    | nil => simp
    | append_singleton m b _ =>
      simp [List.reverse_append, List.dropLast_append_of_ne_nil]

private theorem walkInternals_reverse {x y : V} (p : G.Walk x y) :
    ∀ z, z ∈ walkInternals p.reverse ↔ z ∈ walkInternals p := by
  intro z
  rw [walkInternals, Walk.support_reverse, list_reverse_tail_dropLast]
  exact List.mem_reverse

private theorem walkInternals_copy {x y x' y' : V} (p : G.Walk x y) (hx : x = x') (hy : y = y') :
    walkInternals (p.copy hx hy) = walkInternals p := by
  subst hx; subst hy; rfl

private theorem isPath_copy {x y x' y' : V} {p : G.Walk x y} (hp : p.IsPath)
    (hx : x = x') (hy : y = y') : (p.copy hx hy).IsPath := by
  subst hx; subst hy; exact hp

/-- Lift a walk in a graph `K'` along a family of edge-walks `pOf` into `G`. -/
private def liftSubWalk {W : Type v} {K' : SimpleGraph W} (emb : W ↪ V)
    (pOf : ∀ {u v : W}, K'.Adj u v → G.Walk (emb u) (emb v)) :
    ∀ {a b : W}, K'.Walk a b → G.Walk (emb a) (emb b)
  | _, _, .nil => .nil
  | _, _, .cons h q => (pOf h).append (liftSubWalk emb pOf q)

private theorem walkInternals_nonempty_of_two_le_length {x y : V} (p : G.Walk x y)
    (h2 : 2 ≤ p.length) : (walkInternals p).length ≥ 1 := by
  have hlen : p.support.length = p.length + 1 := Walk.length_support p
  simp only [walkInternals, List.length_dropLast, List.length_tail, hlen]
  omega

/-- Concatenating two internally vertex-disjoint simple paths between `x ≠ y` produces a simple
cycle of length `p.length + q.length`. -/
private theorem isCycle_append_reverse_of_disjoint {x y : V} (_hxy : x ≠ y)
    (p q : G.Walk x y) (hp : p.IsPath) (hq : q.IsPath)
    (hp2 : 2 ≤ p.length) (_hq2 : 2 ≤ q.length)
    (hdisj : ∀ z, z ∈ walkInternals p → z ∉ walkInternals q) :
    (p.append q.reverse).IsCycle := by
  cases p with
  | nil => simp at hp2
  | @cons _ w _ hxw p' =>
    change (Walk.cons hxw (p'.append q.reverse)).IsCycle
    rw [Walk.cons_isCycle_iff]
    have hp'_path : p'.IsPath := hp.of_cons
    have hqr_path : q.reverse.IsPath := hq.reverse
    have hx_not_p' : x ∉ p'.support := by
      have hnd := hp.support_nodup; simp only [Walk.support_cons, List.nodup_cons] at hnd; exact hnd.1
    have hw_ne_y : w ≠ y := by
      rintro rfl
      cases p' with
      | nil => simp at hp2
      | cons _ p1 =>
        have hnd := hp'_path.support_nodup
        simp only [Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 (Walk.end_mem_support p1)
    have hw_in_int : w ∈ walkInternals (.cons hxw p') :=
      mem_walkInternals_of_mem_support (.cons hxw p')
        (by simp [Walk.support_cons]) hxw.ne.symm hw_ne_y
    have hpath : (p'.append q.reverse).IsPath := by
      rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
      refine ⟨hp'_path.support_nodup, hqr_path.support_nodup.tail, fun z hz1 z' hz2 hzz => ?_⟩
      subst hzz
      have hzy : z ≠ y := by
        have hnd := hqr_path.support_nodup
        have hcons : q.reverse.support = y :: q.reverse.support.tail := by
          cases q.reverse <;> rfl
        rw [hcons, List.nodup_cons] at hnd
        rintro rfl; exact hnd.1 hz2
      have hzx : z ≠ x := fun h => hx_not_p' (h ▸ hz1)
      have hz_p : z ∈ walkInternals (.cons hxw p') :=
        mem_walkInternals_of_mem_support (.cons hxw p')
          (List.mem_cons_of_mem _ hz1) hzx hzy
      have hz_qr : z ∈ walkInternals q.reverse :=
        mem_walkInternals_of_mem_support q.reverse (List.mem_of_mem_tail hz2) hzy hzx
      exact hdisj z hz_p ((walkInternals_reverse q z).mp hz_qr)
    refine ⟨hpath, ?_⟩
    rw [Walk.edges_append, List.mem_append, not_or]
    refine ⟨?_, ?_⟩
    · intro hmem
      exact hx_not_p' (Walk.fst_mem_support_of_mem_edges p' hmem)
    · intro hmem
      have hw_qr : w ∈ q.reverse.support := Walk.snd_mem_support_of_mem_edges q.reverse hmem
      have hw_int_q : w ∈ walkInternals q :=
        (walkInternals_reverse q w).mp
          (mem_walkInternals_of_mem_support q.reverse hw_qr hw_ne_y hxw.ne.symm)
      exact hdisj w hw_in_int hw_int_q

/-- **Theorem 3.8** (Ducoffe–Dumitru, arXiv:2609.28594v1). A minimal counterexample `G` contains
no `2^j`-subdivision (`j ≥ 1`) of any nonempty finite multigraph `K` of minimum degree at least
three. -/
theorem IsMinCounterexample.no_dyadic_subdivision [Fintype V] [DecidableRel G.Adj]
    {W E : Type v} [Fintype W] [Fintype E] [DecidableEq W]
    (hG : IsMinCounterexample G) [Nonempty W]
    (K : FinMultigraph W E) (hdeg : ∀ w : W, 3 ≤ K.deg w) {j : ℕ} (hj : 1 ≤ j) :
    ¬HasSubdivision G K (2 ^ j) := by
  classical
  rintro ⟨S⟩
  have ht2 : 2 ≤ 2 ^ j := by
    have : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj
    simpa using this
  -- Step 1: K has no loops (else a cycle of length 2^j in G)
  have hno_loop : ∀ e : E, K.src e ≠ K.dst e := by
    intro e hloop
    exact hG.no_dyadic ⟨j, S.emb (K.src e), (S.path e).copy rfl (congrArg S.emb hloop.symm),
      S.loop_ok e hloop, by rw [Walk.length_copy, S.len e]⟩
  -- Step 2: K has no parallel edges (else a cycle of length 2^(j+1) in G)
  have hno_par : ∀ {e₁ e₂ : E}, s(K.src e₁, K.dst e₁) = s(K.src e₂, K.dst e₂) → e₁ = e₂ := by
    intro e₁ e₂ heq
    by_contra hne
    rcases Sym2.eq_iff.mp heq with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · let q : G.Walk (S.emb (K.src e₁)) (S.emb (K.dst e₁)) :=
        (S.path e₂).copy (congrArg S.emb hs.symm) (congrArg S.emb hd.symm)
      have hq_path : q.IsPath := isPath_copy (S.path_ok e₂ (hno_loop e₂)) _ _
      have hq_len : q.length = 2 ^ j := by rw [Walk.length_copy, S.len e₂]
      have hq_disj : ∀ z, z ∈ walkInternals (S.path e₁) → z ∉ walkInternals q := by
        intro z hz hzq
        rw [walkInternals_copy] at hzq
        exact S.internals_disj hne z hz hzq
      have hcyc := isCycle_append_reverse_of_disjoint
        (S.emb.injective.ne (hno_loop e₁)) (S.path e₁) q
        (S.path_ok e₁ (hno_loop e₁)) hq_path (by rw [S.len e₁]; exact ht2)
        (by rw [hq_len]; exact ht2) hq_disj
      refine hG.no_dyadic ⟨j + 1, S.emb (K.src e₁), (S.path e₁).append q.reverse, hcyc, ?_⟩
      rw [Walk.length_append, Walk.length_reverse, S.len e₁, hq_len, pow_succ]
      omega
    · let q : G.Walk (S.emb (K.src e₁)) (S.emb (K.dst e₁)) :=
        (S.path e₂).reverse.copy (congrArg S.emb hs.symm) (congrArg S.emb hd.symm)
      have hq_path : q.IsPath := isPath_copy (S.path_ok e₂ (hno_loop e₂)).reverse _ _
      have hq_len : q.length = 2 ^ j := by rw [Walk.length_copy, Walk.length_reverse, S.len e₂]
      have hq_disj : ∀ z, z ∈ walkInternals (S.path e₁) → z ∉ walkInternals q := by
        intro z hz hzq
        rw [walkInternals_copy] at hzq
        exact S.internals_disj hne z hz ((walkInternals_reverse (S.path e₂) z).mp hzq)
      have hcyc := isCycle_append_reverse_of_disjoint
        (S.emb.injective.ne (hno_loop e₁)) (S.path e₁) q
        (S.path_ok e₁ (hno_loop e₁)) hq_path (by rw [S.len e₁]; exact ht2)
        (by rw [hq_len]; exact ht2) hq_disj
      refine hG.no_dyadic ⟨j + 1, S.emb (K.src e₁), (S.path e₁).append q.reverse, hcyc, ?_⟩
      rw [Walk.length_append, Walk.length_reverse, S.len e₁, hq_len, pow_succ]
      omega
  -- Step 3: Underlying simple graph K' on W
  let K' : SimpleGraph W :=
    { Adj u v := ∃ e : E, s(K.src e, K.dst e) = s(u, v)
      symm := ⟨fun _ _ ⟨e, he⟩ => ⟨e, he.trans Sym2.eq_swap⟩⟩
      loopless := ⟨fun u ⟨e, he⟩ => by
        rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hno_loop e (h1.trans h2.symm)⟩ }
  have hK'_deg : ∀ w : W, 3 ≤ K'.degree w := by
    intro w
    have hcard : K'.degree w = K.deg w := by
      rw [← K'.card_neighborFinset_eq_degree, FinMultigraph.deg]
      have hdisj : Disjoint (Finset.univ.filter fun e : E => K.src e = w)
          (Finset.univ.filter fun e : E => K.dst e = w) := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        rw [Finset.mem_filter] at h1 h2
        exact hno_loop e (h1.2.trans h2.2.symm)
      rw [← Finset.card_union_of_disjoint hdisj]
      symm
      refine Finset.card_bij
        (fun e _ => if K.src e = w then K.dst e else K.src e) ?_ ?_ ?_
      · intro e he
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at he
        rw [SimpleGraph.mem_neighborFinset]
        rcases he with ⟨_, hs⟩ | ⟨_, hd⟩
        · simp only [hs, ↓reduceIte]; exact ⟨e, by rw [hs]⟩
        · have hne : K.src e ≠ w := fun h => hno_loop e (h.trans hd.symm)
          simp only [hne, ↓reduceIte]; exact ⟨e, by rw [hd, Sym2.eq_swap]⟩
      · intro e₁ he₁ e₂ he₂ heq
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at he₁ he₂
        apply hno_par
        rcases he₁ with ⟨_, hs₁⟩ | ⟨_, hd₁⟩ <;> rcases he₂ with ⟨_, hs₂⟩ | ⟨_, hd₂⟩
        · simp only [hs₁, hs₂, ↓reduceIte] at heq; rw [hs₁, hs₂, heq]
        · have hne₂ : K.src e₂ ≠ w := fun h => hno_loop e₂ (h.trans hd₂.symm)
          simp only [hs₁, hne₂, ↓reduceIte] at heq; rw [hs₁, hd₂, heq, Sym2.eq_swap]
        · have hne₁ : K.src e₁ ≠ w := fun h => hno_loop e₁ (h.trans hd₁.symm)
          simp only [hne₁, hs₂, ↓reduceIte] at heq; rw [hd₁, hs₂, heq, Sym2.eq_swap]
        · have hne₁ : K.src e₁ ≠ w := fun h => hno_loop e₁ (h.trans hd₁.symm)
          have hne₂ : K.src e₂ ≠ w := fun h => hno_loop e₂ (h.trans hd₂.symm)
          simp only [hne₁, hne₂, ↓reduceIte] at heq; rw [hd₁, hd₂, heq]
      · intro u hu
        obtain ⟨e, he⟩ := (K'.mem_neighborFinset _ _).mp hu
        rcases Sym2.eq_iff.mp he with ⟨hs, hd⟩ | ⟨hs, hd⟩
        · refine ⟨e, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩), ?_⟩
          simp [hs, hd]
        · refine ⟨e, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩), ?_⟩
          have hne : K.src e ≠ w := fun h => hno_loop e (h.trans hd.symm)
          split_ifs with h
          · exact (hne h).elim
          · exact hs
    rw [hcard]; exact hdeg w
  -- Lift any edge of K' to its subdivision walk of length 2^j in G
  have edgeWalk : ∀ (u v : W), K'.Adj u v →
      ∃ (e : E) (p : G.Walk (S.emb u) (S.emb v)),
        s(K.src e, K.dst e) = s(u, v) ∧ p.IsPath ∧ p.length = 2 ^ j ∧
          (∀ z, z ∈ walkInternals p ↔ z ∈ walkInternals (S.path e)) := by
    intro u v ⟨e, he⟩
    rcases Sym2.eq_iff.mp he with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · refine ⟨e, (S.path e).copy (congrArg S.emb hs) (congrArg S.emb hd), he,
        isPath_copy (S.path_ok e (hno_loop e)) _ _, by rw [Walk.length_copy, S.len e],
        fun z => by rw [walkInternals_copy]⟩
    · refine ⟨e, (S.path e).reverse.copy (congrArg S.emb hd) (congrArg S.emb hs), he,
        isPath_copy (S.path_ok e (hno_loop e)).reverse _ _,
        by rw [Walk.length_copy, Walk.length_reverse, S.len e],
        fun z => by rw [walkInternals_copy]; exact walkInternals_reverse (S.path e) z⟩
  choose eOf pOf heOf hpOf hlenOf hintOf using edgeWalk
  -- Lift any walk in K' to G
  let liftSub := @liftSubWalk V G W K' S.emb (fun {a b} (h : K'.Adj a b) => pOf a b h)
  have liftSub_len : ∀ {a b : W} (q : K'.Walk a b), (liftSub q).length = 2 ^ j * q.length := by
    intro a b q
    induction q with
    | nil => simp [liftSub, liftSubWalk]
    | @cons u v w h q' ih =>
      simp only [liftSub, liftSubWalk, Walk.length_append, Walk.length_cons, hlenOf u v h] at ih ⊢
      rw [ih, Nat.mul_add, Nat.mul_one, Nat.add_comm]
  have mem_liftSub_sup : ∀ {a b : W} (q : K'.Walk a b) {z : V},
      z ∈ (liftSub q).support →
        (∃ w ∈ q.support, z = S.emb w) ∨
        (∃ (u v : W) (h : K'.Adj u v), s(u, v) ∈ q.edges ∧ z ∈ walkInternals (S.path (eOf u v h))) := by
    intro a b q
    induction q with
    | nil =>
      intro z hz
      simp only [liftSub, liftSubWalk, Walk.support_nil, List.mem_singleton] at hz
      exact Or.inl ⟨_, by simp, hz⟩
    | @cons u v c h q' ih =>
      intro z hz
      dsimp only [liftSub, liftSubWalk] at hz
      rw [Walk.support_append, List.mem_append] at hz
      rcases hz with hz1 | hz2
      · by_cases hzu : z = S.emb u
        · exact Or.inl ⟨u, by simp, hzu⟩
        · by_cases hzv : z = S.emb v
          · exact Or.inl ⟨v, List.mem_cons_of_mem _ (Walk.start_mem_support q'), hzv⟩
          · exact Or.inr ⟨u, v, h, by simp,
              (hintOf u v h z).mp (mem_walkInternals_of_mem_support (pOf u v h) hz1 hzu hzv)⟩
      · rcases ih (List.mem_of_mem_tail hz2) with ⟨w, hw, rfl⟩ | ⟨x, y, hxy, he, hz'⟩
        · exact Or.inl ⟨w, List.mem_cons_of_mem _ hw, rfl⟩
        · exact Or.inr ⟨x, y, hxy, List.mem_cons_of_mem _ he, hz'⟩
  -- Lifting a path in K' yields a path in G
  have liftSub_path : ∀ {a b : W} {q : K'.Walk a b}, q.IsPath → (liftSub q).IsPath := by
    intro a b q hq
    induction q with
    | nil => exact Walk.IsPath.nil
    | @cons u v c h q' ih =>
      have hq'_p : q'.IsPath := hq.of_cons
      have hlift_q' : (liftSub q').IsPath := ih hq'_p
      have hu_not : u ∉ q'.support := by
        have hnd := hq.support_nodup; simp only [Walk.support_cons, List.nodup_cons] at hnd; exact hnd.1
      have he_not : s(u, v) ∉ q'.edges := by
        have hnd := hq.edges_nodup; simp only [Walk.edges_cons, List.nodup_cons] at hnd; exact hnd.1
      dsimp only [liftSub, liftSubWalk]
      rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
      refine ⟨(hpOf u v h).support_nodup, hlift_q'.support_nodup.tail, fun z hz1 z' hz2 hzz => ?_⟩
      subst hzz
      have hzv : z ≠ S.emb v := by
        have hnd := hlift_q'.support_nodup
        have hcons : (liftSub q').support = S.emb v :: (liftSub q').support.tail :=
          (fun {x y} (w : G.Walk x y) => show w.support = x :: w.support.tail by cases w <;> rfl)
            (liftSub q')
        rw [hcons, List.nodup_cons] at hnd
        rintro rfl; exact hnd.1 hz2
      rcases mem_liftSub_sup q' (List.mem_of_mem_tail hz2) with ⟨w, hw, rfl⟩ | ⟨x, y, hxy, he, hzin⟩
      · by_cases hwu : w = u
        · exact hu_not (hwu ▸ hw)
        · have hzw_int : S.emb w ∈ walkInternals (pOf u v h) :=
            mem_walkInternals_of_mem_support (pOf u v h) hz1 (S.emb.injective.ne hwu) hzv
          exact S.internals_disj_branch (eOf u v h) w ((hintOf u v h _).mp hzw_int)
      · by_cases hzu : z = S.emb u
        · exact S.internals_disj_branch (eOf x y hxy) u (hzu ▸ hzin)
        · have hz_int : z ∈ walkInternals (S.path (eOf u v h)) :=
            (hintOf u v h z).mp (mem_walkInternals_of_mem_support (pOf u v h) hz1 hzu hzv)
          have hne_e : eOf u v h ≠ eOf x y hxy := by
            intro heqe
            have : s(u, v) = s(x, y) := (heOf u v h).symm.trans (heqe ▸ heOf x y hxy)
            exact he_not (this ▸ he)
          exact S.internals_disj hne_e z hz_int hzin
  -- K' has no dyadic cycle!
  have hK'_no : ¬HasDyadicCycle K' := by
    rintro ⟨k, u, c, hcyc, hlen⟩
    cases c with
    | nil => exact (hcyc.ne_nil rfl).elim
    | @cons _ v _ h q =>
      have hq_path : q.IsPath := (Walk.cons_isCycle_iff q h).mp hcyc |>.1
      have he_not : s(u, v) ∉ q.edges := (Walk.cons_isCycle_iff q h).mp hcyc |>.2
      have hq_lifted : (liftSub q).IsPath := liftSub_path hq_path
      have hdisj : ∀ z, z ∈ walkInternals (pOf u v h) → z ∉ walkInternals (liftSub q).reverse := by
        intro z hz hzr
        have hz_q := (walkInternals_reverse (liftSub q) z).mp hzr
        have hz_e := (hintOf u v h z).mp hz
        rcases mem_liftSub_sup q (mem_support_of_mem_walkInternals _ hz_q) with
          ⟨w, -, rfl⟩ | ⟨x, y, hxy, he, hzin⟩
        · exact S.internals_disj_branch (eOf u v h) w hz_e
        · have hne_e : eOf u v h ≠ eOf x y hxy := by
            intro heqe
            exact he_not (((heOf u v h).symm.trans (heqe ▸ heOf x y hxy)) ▸ he)
          exact S.internals_disj hne_e z hz_e hzin
      have hq_len : 2 ≤ (liftSub q).reverse.length := by
        rw [Walk.length_reverse, liftSub_len]
        have h3 := hcyc.three_le_length
        simp only [Walk.length_cons] at h3
        have h1 : 1 ≤ q.length := by omega
        calc 2 ≤ 2 ^ j := ht2
          _ = 2 ^ j * 1 := (Nat.mul_one _).symm
          _ ≤ 2 ^ j * q.length := Nat.mul_le_mul_left _ h1
      have hcycG := isCycle_append_reverse_of_disjoint
        (S.emb.injective.ne h.ne) (pOf u v h) (liftSub q).reverse
        (hpOf u v h) hq_lifted.reverse (by rw [hlenOf u v h]; exact ht2) hq_len hdisj
      refine hG.no_dyadic ⟨j + k, S.emb u, (pOf u v h).append (liftSub q).reverse.reverse, hcycG, ?_⟩
      rw [Walk.length_append, Walk.length_reverse, Walk.length_reverse, hlenOf u v h, liftSub_len]
      simp only [Walk.length_cons] at hlen
      rw [pow_add, ← hlen, Nat.mul_add, Nat.mul_one, Nat.add_comm]
  -- Step 4: |W| < |V| because K' has at least one edge, whose subdivision path contributes an
  -- internal vertex outside range S.emb!
  have hlt : Fintype.card W < Fintype.card V := by
    obtain ⟨w₀⟩ := ‹Nonempty W›
    have hpos : 0 < #(K'.neighborFinset w₀) := by
      rw [K'.card_neighborFinset_eq_degree]; have := hK'_deg w₀; omega
    obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp hpos
    obtain ⟨e₀, -⟩ := (K'.mem_neighborFinset _ _).mp hw₁
    have hint_len := walkInternals_nonempty_of_two_le_length (S.path e₀) (by rw [S.len e₀]; exact ht2)
    have hne_int : walkInternals (S.path e₀) ≠ [] := by
      intro h; simp [h] at hint_len
    let z₀ := (walkInternals (S.path e₀)).head hne_int
    have hz₀_mem : z₀ ∈ walkInternals (S.path e₀) := List.head_mem hne_int
    have hz₀_not : z₀ ∉ (Finset.univ.map S.emb : Finset V) := by
      intro hmem
      obtain ⟨w, -, hw⟩ := Finset.mem_map.mp hmem
      exact S.internals_disj_branch e₀ w (hw ▸ hz₀_mem)
    have hssub : (Finset.univ.map S.emb : Finset V) ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ _, fun h => hz₀_not (h ▸ Finset.mem_univ z₀)⟩
    calc Fintype.card W = #(Finset.univ.map S.emb : Finset V) := by
          rw [Finset.card_map, Finset.card_univ]
      _ < #(Finset.univ : Finset V) := Finset.card_lt_card hssub
      _ = Fintype.card V := Finset.card_univ
  exact hG.not_counterexample_of_card_lt hlt ⟨‹Nonempty W›, hK'_deg, hK'_no⟩

end Subdivisions

end MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru
