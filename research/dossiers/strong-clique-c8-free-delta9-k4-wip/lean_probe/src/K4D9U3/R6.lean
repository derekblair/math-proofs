module

public import K4D9U3.Sound
public import K4D9U3.R6B

/-!
K4D9U3.R6 — graph part of rule R6 (W-pair C8 + per-Q-vertex spare) for the Δ=9 (4,3) checker (K4D9U3 copy by nu3/mknu.py; native, Neon review pending).
Mathlib.

`recL6` is `recL` with the leaf test strengthened to `wcheck asg && r6all asg wit`.
`r6all`: for every u, nW_u ≤ Σ_{S ∈ adm u} cap6 S, where
  * cap6 S = 1 if the certificate `wit` holds a self-conflict witness for S: two vertex-disjoint Q-paths
    a…x and b…y with 6 vertices in total and a, x, b, y ∈ S (two distinct W-neighbours t, t' of uu u whose
    Q-neighbourhoods contain S would close the C8 t, a…x, t', b…y, t);
  * cap6 S = 1000 if S = 0 (no constraint);
  * else cap6 S = min_{b ∈ S} (9 − |lam b| − deg_Q b) (spare degree of e b).
Soundness (`r6_true`): map each t ∈ N_W(uu u) to an admissible type T ⊆ S_t (`adm_sub`); the fibre of S has
≤ cap6 S elements; so nW_u ≤ |N_W(uu u)| ≤ Σ cap6.
`chkX6`: a CertX tree with extra `.r6` leaves (refuting r6all); every old leaf is reused via `recL6_le`.
`not_hyp_of_cert6`: a passing tree refutes the cell.
-/

@[expose] public section
namespace K4D9U3
open SimpleGraph K4D9C3 K4D10M Finset

/-! ### graph part -/

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G C : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel C.Adj] {uu e : Nat → V} {q : Nat}
  {cq F : List (Nat × Nat)} {m : List Nat}

theorem adjT_of_sub {S : Nat} {s : V} (hT : Sub S (St G e q s)) {x : Nat} (hx : mem S x = true) : G.Adj s (e x) :=
  ((mem_St s x).1 (hT x hx)).2

/-- two distinct W-neighbours whose Q-neighbourhoods contain a self-conflicting S close a C8 -/
theorem selfOK_c8 (H : Hyp G C uu e q cq F m) {S : Nat} {P1 P2 : List Nat}
    (hs : selfOK (mkCtx q cq F m) S P1 P2 = true) {t t' : V} {u : Nat}
    (ht : t ∈ NWC C uu e q u) (ht' : t' ∈ NWC C uu e q u) (hne : t ≠ t')
    (hT : Sub S (St G e q t)) (hT' : Sub S (St G e q t')) : False := by
  match P1, P2, hs with
  | [], _, hs => simp [selfOK] at hs
  | _ :: _, [], hs => simp [selfOK] at hs
  | a :: l, b :: l2, hs =>
    simp only [selfOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hs
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hw1, hw2⟩, hnd⟩, hq⟩, hlen⟩, hSa⟩, hSx⟩, hSb⟩, hSy⟩ := hs
    have hq' : ∀ x ∈ (a :: l) ++ (b :: l2), x < q := hq
    have hq1 : ∀ x ∈ a :: l, x < q := fun x hx => hq' x (List.mem_append_left _ hx)
    have hq2 : ∀ x ∈ b :: l2, x < q := fun x hx => hq' x (List.mem_append_right _ hx)
    have hnd' : ((a :: l) ++ (b :: l2)).Nodup := hnd
    have hnd1 : (a :: l).Nodup := hnd'.sublist (List.sublist_append_left _ _)
    have hnd2 : (b :: l2).Nodup := hnd'.sublist (List.sublist_append_right _ _)
    have hdis := (List.nodup_append.1 hnd').2.2
    have hw1' : walkOK (adjQ cq) a l := walkB_ok _ l a hw1
    have hw2' : walkOK (adjQ cq) b l2 := walkB_ok _ l2 b hw2
    have hv := vchain_append G.Adj ((b :: l2).map e) [t] (qchain H l2 b hw2' hq2) trivial (by
      intro x hx y hy
      rw [getLast_map_lastOf] at hx
      simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at hx hy
      subst hx; subst hy
      exact (adjT_of_sub hT hSy).symm)
    apply c8_qpath_w H a l (t' :: ((b :: l2).map e ++ [t])) hw1' hnd1 hq1
    · simp only [List.length_cons, List.length_append, List.length_map, List.length_nil]; omega
    · exact List.cons_ne_nil _ _
    · refine List.nodup_cons.2 ⟨?_, List.nodup_append.2 ⟨?_, List.nodup_singleton _, ?_⟩⟩
      · intro hm
        rcases List.mem_append.1 hm with hm | hm
        · obtain ⟨x, hx, hxe⟩ := List.mem_map.1 hm
          exact notQ_of_NWC ht' x (hq2 x hx) hxe.symm
        · exact hne (List.mem_singleton.1 hm).symm
      · exact List.Nodup.map_on (fun x hx y hy hxy => H.einj x (hq2 x hx) y (hq2 y hy) hxy) hnd2
      · intro z hz z' hz' hzz
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
        rw [List.mem_singleton.1 hz'] at hzz
        exact notQ_of_NWC ht x (hq2 x hx) hzz.symm
    · show G.Adj t' (e b) ∧ vchain G.Adj (e b :: (List.map e l2 ++ [t]))
      exact ⟨adjT_of_sub hT' hSb, hv⟩
    · intro z hz hz2
      obtain ⟨y, hy, hye⟩ := List.mem_map.1 hz2
      rcases List.mem_cons.1 hz with rfl | hz
      · exact notQ_of_NWC ht' y (hq1 y hy) hye.symm
      rcases List.mem_append.1 hz with hz | hz
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
        have := H.einj y (hq1 y hy) x (hq2 x hx) hye
        subst this
        exact hdis y hy y hx rfl
      · rw [List.mem_singleton.1 hz] at hye
        exact notQ_of_NWC ht y (hq1 y hy) hye.symm
    · intro y hy
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hy; exact (adjT_of_sub hT' hSx).symm
    · intro y hy
      have hlast : (t' :: (List.map e (b :: l2) ++ [t])).getLast? = some t := by
        rw [← List.cons_append, List.getLast?_append]; simp
      rw [Option.mem_def, hlast, Option.some.injEq] at hy
      subst hy; exact adjT_of_sub hT hSa

/-- the fibre bound -/
theorem fiber_cap (H : Hyp G C uu e q cq F m) (asg : List (Nat × Nat))
    (hlk : ∀ a < q, lookup asg a = lamN G uu e a) (wit : List (Nat × List Nat × List Nat)) {u : Nat}
    (S : Nat) (hS : S ∈ (mkCtx q cq F m).adm asg u)
    (W0 : Finset V) (hW : W0 ⊆ NWC C uu e q u) (hsub : ∀ t ∈ W0, Sub S (St G e q t)) :
    W0.card ≤ cap6 (mkCtx q cq F m) asg wit S := by
  unfold cap6
  split_ifs with h1 h2
  · obtain ⟨w, _, hw⟩ := List.any_eq_true.1 h1
    simp only [Bool.and_eq_true, beq_iff_eq] at hw
    obtain ⟨_, hw⟩ := hw
    apply Finset.card_le_one.2
    intro t ht t' ht'
    by_contra hne
    exact selfOK_c8 H hw (hW ht) (hW ht') hne (hsub t ht) (hsub t' ht')
  · have hsub2 : W0 ⊆ G.neighborFinset (uu u) := by
      intro t ht
      rw [mem_neighborFinset]
      exact H.sc.1 (cadj_of_NWC (hW ht))
    have h3 := card_le_card hsub2
    rw [card_neighborFinset_eq_degree] at h3
    have := H.deg (uu u)
    omega
  · have hS0 : S ≠ 0 := by intro h0; rw [h0] at h2; exact h2 rfl
    have hSlt : S < 2 ^ q := by
      unfold Ctx.adm at hS
      simp only [List.mem_filter, List.mem_range] at hS
      exact hS.1
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hS0
    have hiq : i < q := by
      apply Decidable.byContradiction
      intro hn
      have : S < 2 ^ i := Nat.lt_of_lt_of_le hSlt (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow this] at hi; exact absurd hi (by decide)
    have hb : mem S i = true := by rw [mem_iff_testBit]; exact hi
    have hne : (((List.range (mkCtx q cq F m).q).filter fun b => mem S b).map
        fun b => 9 - popc 3 (lookup asg b) - getL (mkCtx q cq F m).degQ b) ≠ [] :=
      List.ne_nil_of_mem (List.mem_map_of_mem
        (List.mem_filter.2 ⟨List.mem_range.2 (show i < (mkCtx q cq F m).q from hiq), hb⟩))
    obtain ⟨j, hj, hjeq⟩ := List.mem_map.1 (minL_mem _ hne)
    rw [← hjeq]
    simp only [List.mem_filter, List.mem_range] at hj
    obtain ⟨hjq, hjS⟩ := hj
    have hjq' : j < q := hjq
    rw [hlk j hjq', getL_degQ j hjq']
    have hsub2 : W0 ⊆ G.neighborFinset (e j) \ (Uset uu ∪ Qset e q) := by
      intro t ht
      have htN := hW ht
      simp only [mem_sdiff, mem_union, mem_neighborFinset, not_or]
      refine ⟨(adjT_of_sub (hsub t ht) hjS).symm, ?_, ?_⟩
      · intro hU; obtain ⟨w, hw, rfl⟩ := mem_Uset.1 hU; exact notU_of_NWC htN w hw rfl
      · intro hQ
        simp only [Qset, mem_image, mem_range] at hQ
        obtain ⟨b, hb', rfl⟩ := hQ
        exact notQ_of_NWC htN b hb' rfl
    have h3 := card_le_card hsub2
    have h4 := nbr_split H j hjq'
    omega

/-- R6 soundness: the actual labelling passes `r6all` -/
theorem r6_true (H : Hyp G C uu e q cq F m) (v0 : V) (asg : List (Nat × Nat))
    (hlk : ∀ a < q, lookup asg a = lamN G uu e a) (wit : List (Nat × List Nat × List Nat)) :
    r6all (mkCtx q cq F m) asg wit = true := by
  classical
  unfold r6all
  rw [List.all_eq_true]
  intro u hu
  have hu4 := List.mem_range.1 hu
  rw [decide_eq_true_eq]
  have hex : ∀ t ∈ NWC C uu e q u, ∃ T ∈ (mkCtx q cq F m).adm asg u, Sub T (St G e q t) :=
    fun t ht => adm_sub H v0 asg hlk hu4 ht
  let τ : V → Nat := fun t => if h : t ∈ NWC C uu e q u then Classical.choose (hex t h) else 0
  have hτ : ∀ t ∈ NWC C uu e q u, τ t ∈ (mkCtx q cq F m).adm asg u ∧ Sub (τ t) (St G e q t) := by
    intro t ht
    simp only [τ, dif_pos ht]
    exact Classical.choose_spec (hex t ht)
  have hnd : ((mkCtx q cq F m).adm asg u).Nodup := by
    unfold Ctx.adm; exact List.Nodup.filter _ List.nodup_range
  have h1 := nW_le H u hu4
  rw [← cnt_eq asg hlk u] at h1
  have h2 : (NWC C uu e q u).card = ∑ S ∈ ((mkCtx q cq F m).adm asg u).toFinset,
      ((NWC C uu e q u).filter fun t => τ t = S).card :=
    Finset.card_eq_sum_card_fiberwise (fun t ht => List.mem_toFinset.2 (hτ t ht).1)
  have h3 : ∑ S ∈ ((mkCtx q cq F m).adm asg u).toFinset, ((NWC C uu e q u).filter fun t => τ t = S).card ≤
      ∑ S ∈ ((mkCtx q cq F m).adm asg u).toFinset, cap6 (mkCtx q cq F m) asg wit S := by
    apply Finset.sum_le_sum
    intro S hS
    apply fiber_cap H asg hlk wit S (List.mem_toFinset.1 hS) _ (Finset.filter_subset _ _)
    intro t ht
    simp only [Finset.mem_filter] at ht
    have := (hτ t ht.1).2
    rw [ht.2] at this; exact this
  rw [List.sum_toFinset (cap6 (mkCtx q cq F m) asg wit) hnd] at h3
  have h4 : (mkCtx q cq F m).m.getD u 0 - cntW asg (mkCtx q cq F m).q u =
      m.getD u 0 - ((List.range q).filter fun a => mem (lookup asg a) u).length := rfl
  rw [h4]
  omega

theorem recL6_true (H : Hyp G C uu e q cq F m) (v0 : V) (wit : List (Nat × List Nat × List Nat)) :
    ∀ (rest : List Nat) (asg : List (Nat × Nat)),
    (∀ p ∈ asg, p.2 = lamN G uu e p.1) → (∀ a ∈ rest, a < q) → (∀ a < q, a ∈ rest ∨ ∃ p ∈ asg, p.1 = a) →
    (mkCtx q cq F m).recL6 wit rest asg = true := by
  intro rest
  induction rest with
  | nil =>
    intro asg hasg _ hcov
    unfold Ctx.recL6
    have hlk : ∀ a < q, lookup asg a = lamN G uu e a := by
      intro a ha
      refine lookup_eq asg hasg a ?_
      rcases hcov a ha with h | h
      · simp at h
      · exact h
    rw [Bool.and_eq_true]
    exact ⟨wcheck_true H v0 asg hlk, r6_true H v0 asg hlk wit⟩
  | cons a rest ih =>
    intro asg hasg hrest hcov
    unfold Ctx.recL6
    have ha := hrest a (by simp)
    refine List.any_eq_true.2 ⟨lamN G uu e a, List.mem_range.2 (lamN_lt a), ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨deg_ok H a ha, r1_ok H v0 a a⟩, ?_⟩, ?_⟩
    · rw [List.all_eq_true]
      intro p hp
      rw [hasg p hp]; exact r1_ok H v0 a p.1
    · apply ih
      · intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · rfl
        · exact hasg p hp
      · exact fun x hx => hrest x (List.mem_cons_of_mem _ hx)
      · intro x hx
        rcases hcov x hx with h | ⟨p, hp, hpx⟩
        · rcases List.mem_cons.1 h with rfl | h
          · exact Or.inr ⟨(x, lamN G uu e x), by simp, rfl⟩
          · exact Or.inl h
        · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, hpx⟩

theorem not_hyp_of_rec6 (c : Ctx) (ord : List Nat) (wit : List (Nat × List Nat × List Nat))
    (hc : mkCtx q cq F m = c) (ho : orderQ c = ord) (h1 : c.recL6 wit ord [] = false) : ¬ Hyp G C uu e q cq F m := by
  intro H
  subst hc; subst ho
  rw [recL6_true H (uu 0) wit (orderQ (mkCtx q cq F m)) []
    (by intro p hp; simp at hp)
    (fun a ha => by have := (mem_orderQ _ a).1 ha; rwa [mkCtx_q] at this)
    (fun a ha => Or.inl (by rw [mem_orderQ, mkCtx_q]; exact ha))] at h1
  exact absurd h1 (by decide)

/-- a passing R6-extended certificate refutes the cell -/
theorem not_hyp_of_cert6 (c : Ctx) (ord : List Nat) (wit : List (Nat × List Nat × List Nat)) (t : GX6)
    (hc : mkCtx q cq F m = c) (ho : orderQ c = ord) (hnd : invB ord [] = true)
    (ht : chkX6 c wit ord [] t = true) : ¬ Hyp G C uu e q cq F m := by
  intro H
  have h1 := chkX6_sound c wit ord [] t hnd ht
  subst hc; subst ho
  rw [recL6_true H (uu 0) wit (orderQ (mkCtx q cq F m)) []
    (by intro p hp; simp at hp)
    (fun a ha => by have := (mem_orderQ _ a).1 ha; rwa [mkCtx_q] at this)
    (fun a ha => Or.inl (by rw [mem_orderQ, mkCtx_q]; exact ha))] at h1
  exact absurd h1 (by decide)

end K4D9U3
end
