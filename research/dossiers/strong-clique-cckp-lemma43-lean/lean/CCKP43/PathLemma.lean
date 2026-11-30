/-
  `CCKP43/PathLemma.lean`: Path-prepending (`xmPath_prepend_nonM`), mate-lifting helper
  (`xmPath_lift_from_mate`, Repair L4a), isolated-endpoint mate neighbor
  (`mate_has_nbr_of_isolated_edge`, `mate_has_nbr_of_isolated`), CCKP Lemma 4.2 (`lem_path1`),
  and the 3-case Failure Corollary (`xmPath_failure_cases`).
-/

import CCKP43.Special

namespace CCKP43

open scoped Classical
open SimpleGraph

/-! ### 1. Local List-Edge & Tagged-Path Helpers -/

private lemma pathEdges_cons_getLast_pl {V : Type*} (u : V) :
    ∀ (L : List V) (h1 : pathEdges (u :: L) ≠ []) (h2 : pathEdges L ≠ []),
      (pathEdges (u :: L)).getLast h1 = (pathEdges L).getLast h2
  | [], _, h2 => absurd rfl h2
  | [_], _, h2 => absurd rfl h2
  | v :: _ :: _, h1, h2 => by
    change (s(u, v) :: pathEdges (v :: _)).getLast h1 = (pathEdges (v :: _)).getLast h2
    exact List.getLast_cons h2

private lemma pathEdges_ne_nil_of_two_le {V : Type*} :
    ∀ {L : List V}, 2 ≤ L.length → pathEdges L ≠ []
  | [], h => by simp at h
  | [_], h => by simp at h
  | _ :: _ :: _, _ => by simp [pathEdges]

private lemma mem_pathEdges_of_tail {V : Type*} (u : V) :
    ∀ {L : List V} {e : Sym2 V}, e ∈ pathEdges L → e ∈ pathEdges (u :: L)
  | [], _, he => by simp [pathEdges] at he
  | [_], _, he => by simp [pathEdges] at he
  | v :: _ :: _, _, he => by
    change _ ∈ s(u, v) :: pathEdges (v :: _)
    exact List.mem_cons_of_mem _ he

private lemma edge_eq_of_mem_matching {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatchingSet G M) {u v : V} (huv : s(u, v) ∈ M) :
    s(u, mate M u) = s(v, mate M v) := by
  have h1 := ((mate_eq_iff hM).mp huv).2
  have h2 := ((mate_eq_iff hM).mp (Sym2.eq_swap ▸ huv)).2
  rw [h1, h2, Sym2.eq_swap]

private def adjTagsOnly : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => ((b :: t).all (· != a) || (a == b && t.all (· != a))) && adjTagsOnly (b :: t)

private def lastTwoDiff : List ℕ → Bool
  | [] => false
  | [_] => false
  | [a, b] => a != b
  | _ :: b :: c :: t => lastTwoDiff (b :: c :: t)

private lemma adjTagsOnly_head_eq {V : Type*} :
    ∀ {a b : V × ℕ} {t : List (V × ℕ)},
      adjTagsOnly ((a :: b :: t).map Prod.snd) = true →
      ∀ p ∈ b :: t, p.2 = a.2 → p = b
  | a, b, t, hadj, p, hp, hpeq => by
    simp only [List.map_cons, adjTagsOnly, Bool.and_eq_true, Bool.or_eq_true,
      List.all_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hadj
    rcases hadj.1 with hall | ⟨_, hallt⟩
    · exfalso
      exact hall p.2 (List.mem_map.mpr ⟨p, hp, rfl⟩) hpeq
    · rcases List.mem_cons.mp hp with rfl | hpt
      · rfl
      · exfalso
        exact hallt p.2 (List.mem_map.mpr ⟨p, hpt, rfl⟩) hpeq

private lemma nodup_of_adjTagsOnly {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatchingSet G M) (n : ℕ) (edgeOf : ℕ → Sym2 V)
    (hedge : ∀ i < n, ∀ j < n, i ≠ j → edgeOf i ≠ edgeOf j) :
    ∀ T : List (V × ℕ),
      (T.map Prod.fst).IsChain G.Adj →
      (∀ p ∈ T, p.1 ∈ MVerts M ∧ p.2 < n ∧ s(p.1, mate M p.1) = edgeOf p.2) →
      adjTagsOnly (T.map Prod.snd) = true →
      (T.map Prod.fst).Nodup
  | [], _, _, _ => .nil
  | [_], _, _, _ => List.nodup_singleton _
  | a :: b :: t, hch, hspec, hadj => by
    have hch_bt : ((b :: t).map Prod.fst).IsChain G.Adj := (List.isChain_cons_cons.mp hch).2
    have hab_adj : G.Adj a.1 b.1 := (List.isChain_cons_cons.mp hch).1
    have hadj_bt : adjTagsOnly ((b :: t).map Prod.snd) = true := by
      simp only [List.map_cons, adjTagsOnly, Bool.and_eq_true] at hadj
      exact hadj.2
    have hnd_bt := nodup_of_adjTagsOnly hM n edgeOf hedge (b :: t) hch_bt
      (fun p hp => hspec p (List.mem_cons_of_mem a hp)) hadj_bt
    refine List.nodup_cons.mpr ⟨?_, hnd_bt⟩
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨p, hp, hpa⟩ := hmem
    have ha_sp := hspec a List.mem_cons_self
    have hp_sp := hspec p (List.mem_cons_of_mem a hp)
    have htag : p.2 = a.2 := by
      by_contra hne
      have hne_e := hedge p.2 hp_sp.2.1 a.2 ha_sp.2.1 hne
      rw [← hp_sp.2.2, ← ha_sp.2.2, hpa] at hne_e
      exact hne_e rfl
    have hpb : p = b := adjTagsOnly_head_eq hadj p hp htag
    rw [hpb] at hpa
    exact G.loopless.irrefl a.1 (hpa ▸ hab_adj)

private lemma last_not_mem_of_lastTwoDiff {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatchingSet G M) (n : ℕ) (edgeOf : ℕ → Sym2 V)
    (hedge : ∀ i < n, ∀ j < n, i ≠ j → edgeOf i ≠ edgeOf j) :
    ∀ T : List (V × ℕ),
      (∀ p ∈ T, p.1 ∈ MVerts M ∧ p.2 < n ∧ s(p.1, mate M p.1) = edgeOf p.2) →
      lastTwoDiff (T.map Prod.snd) = true →
      ∀ h : pathEdges (T.map Prod.fst) ≠ [], (pathEdges (T.map Prod.fst)).getLast h ∉ M
  | [], _, hdiff, _ => by simp [lastTwoDiff] at hdiff
  | [_], _, hdiff, _ => by simp [lastTwoDiff] at hdiff
  | [a, b], hspec, hdiff, _ => by
    simp only [List.map_cons, List.map_nil, lastTwoDiff, bne_iff_ne, ne_eq] at hdiff
    have ha_sp := hspec a (by simp)
    have hb_sp := hspec b (by simp)
    have hne := hedge a.2 ha_sp.2.1 b.2 hb_sp.2.1 hdiff
    rw [← ha_sp.2.2, ← hb_sp.2.2] at hne
    intro hm
    simp only [List.map_cons, List.map_nil, pathEdges, List.getLast_singleton] at hm
    exact hne (edge_eq_of_mem_matching hM hm)
  | a :: b :: c :: t, hspec, hdiff, h => by
    have hne_bt : pathEdges ((b :: c :: t).map Prod.fst) ≠ [] := by simp [pathEdges]
    have hgl := pathEdges_cons_getLast_pl a.1 ((b :: c :: t).map Prod.fst) h hne_bt
    change (pathEdges (a.1 :: (b :: c :: t).map Prod.fst)).getLast h ∉ M
    rw [hgl]
    have hdiff_bt : lastTwoDiff ((b :: c :: t).map Prod.snd) = true := by
      simpa [List.map_cons, lastTwoDiff] using hdiff
    exact last_not_mem_of_lastTwoDiff hM n edgeOf hedge (b :: c :: t)
      (fun p hp => hspec p (List.mem_cons_of_mem a hp)) hdiff_bt hne_bt

private lemma matching_edges_in_of_adjTagsOnly {V : Type*} {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : IsMatchingSet G M) (n : ℕ) (edgeOf : ℕ → Sym2 V)
    (hedge : ∀ i < n, ∀ j < n, i ≠ j → edgeOf i ≠ edgeOf j) :
    ∀ T : List (V × ℕ),
      (∀ p ∈ T, p.1 ∈ MVerts M ∧ p.2 < n ∧ s(p.1, mate M p.1) = edgeOf p.2) →
      adjTagsOnly (T.map Prod.snd) = true →
      ∀ u ∈ T.map Prod.fst, ∀ v ∈ T.map Prod.fst, s(u, v) ∈ M →
        s(u, v) ∈ pathEdges (T.map Prod.fst)
  | [], _, _, _, hu, _, _, _ => by simp at hu
  | [a], _, _, u, hu, v, hv, huv => by
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hu hv
    subst hu hv
    exact False.elim (G.loopless.irrefl a.1 (G.mem_edgeSet.mp (hM.1 _ huv)))
  | a :: b :: t, hspec, hadj, u, hu, v, hv, huv => by
    have hadj_bt : adjTagsOnly ((b :: t).map Prod.snd) = true := by
      simp only [List.map_cons, adjTagsOnly, Bool.and_eq_true] at hadj
      exact hadj.2
    have hbt_spec : ∀ p ∈ b :: t, p.1 ∈ MVerts M ∧ p.2 < n ∧ s(p.1, mate M p.1) = edgeOf p.2 :=
      fun p hp => hspec p (List.mem_cons_of_mem a hp)
    have h_head : ∀ {p : V × ℕ}, p ∈ b :: t → s(a.1, p.1) ∈ M →
        s(a.1, p.1) ∈ pathEdges ((a :: b :: t).map Prod.fst) := by
      intro p hp hap
      have ha_sp := hspec a List.mem_cons_self
      have hp_sp := hspec p (List.mem_cons_of_mem a hp)
      have htag : p.2 = a.2 := by
        by_contra hne
        have hne_e := hedge p.2 hp_sp.2.1 a.2 ha_sp.2.1 hne
        rw [← hp_sp.2.2, ← ha_sp.2.2] at hne_e
        exact hne_e (edge_eq_of_mem_matching hM hap).symm
      rw [adjTagsOnly_head_eq hadj p hp htag]
      simp [pathEdges]
    change u ∈ a.1 :: (b :: t).map Prod.fst at hu
    change v ∈ a.1 :: (b :: t).map Prod.fst at hv
    rw [List.mem_cons] at hu hv
    rcases hu with rfl | hu_bt <;> rcases hv with rfl | hv_bt
    · exact False.elim (G.loopless.irrefl a.1 (G.mem_edgeSet.mp (hM.1 _ huv)))
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv_bt
      exact h_head hp huv
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu_bt
      rw [Sym2.eq_swap]
      exact h_head hp (Sym2.eq_swap ▸ huv)
    · exact mem_pathEdges_of_tail a.1
        (matching_edges_in_of_adjTagsOnly hM n edgeOf hedge (b :: t) hbt_spec hadj_bt
          u hu_bt v hv_bt huv)

private lemma mk_xmPath_tagged {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatchingSet G M) (n : ℕ) (edgeOf : ℕ → Sym2 V)
    (hedge : ∀ i < n, ∀ j < n, i ≠ j → edgeOf i ≠ edgeOf j)
    {x r : V} {ℓ : ℕ} (T : List (V × ℕ))
    (h1 : 1 ≤ ℓ) (hlen : T.length = ℓ + 1)
    (hch : (T.map Prod.fst).IsChain G.Adj)
    (hspec : ∀ p ∈ T, p.1 ∈ MVerts M ∧ p.2 < n ∧ s(p.1, mate M p.1) = edgeOf p.2)
    (hhead : (T.map Prod.fst).head? = some x)
    (hlast : (T.map Prod.fst).getLast? = some r)
    (hadj : adjTagsOnly (T.map Prod.snd) = true)
    (hdiff : lastTwoDiff (T.map Prod.snd) = true) :
    IsXMPath G M x r ℓ (T.map Prod.fst) :=
  ⟨h1, by simp [hlen], nodup_of_adjTagsOnly hM n edgeOf hedge T hch hspec hadj,
    hch, fun v hv => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv; exact (hspec p hp).1,
    hhead, hlast, last_not_mem_of_lastTwoDiff hM n edgeOf hedge T hspec hdiff,
    matching_edges_in_of_adjTagsOnly hM n edgeOf hedge T hspec hadj⟩

/-! ### 2. Path-Prepending and Mate-Lifting Helpers (Step 6, Repair L4a) -/

/-- Lemma 6.1: Prepending a non-matching edge `x ~ y` (`y ∈ V(M \ {xx'})`) to a
    `(y, M \ {xx'})`-path of length `ℓ` yields an `(x, M)`-path of length `ℓ + 1`. -/
lemma xmPath_prepend_nonM {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)}
    {x y r : V} {ℓ : ℕ} {Q : List V}
    (hM : IsMatchingSet G M) (hx : x ∈ MVerts M)
    (_hy : y ∈ MVerts (M.erase s(x, mate M x))) (hxy : G.Adj x y)
    (hQ : IsXMPath G (M.erase s(x, mate M x)) y r ℓ Q) :
    IsXMPath G M x r (ℓ + 1) (x :: Q) := by
  have hQ_len2 : 2 ≤ Q.length := by have := hQ.len_pos; have := hQ.length_eq; omega
  have hQ_ne : Q ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hx_not_Q : x ∉ Q := fun hxQ =>
    ((mem_MVerts_erase_iff hM hx).mp (hQ.verts_sub x hxQ)).2.1 rfl
  have hmx_not_Q : mate M x ∉ Q := fun hmxQ =>
    ((mem_MVerts_erase_iff hM hx).mp (hQ.verts_sub (mate M x) hmxQ)).2.2 rfl
  have hchain : (x :: Q).IsChain G.Adj := by
    refine List.isChain_cons.mpr ⟨?_, hQ.chain⟩
    intro b hb
    rw [hQ.head_eq, Option.mem_some_iff] at hb
    exact hb ▸ hxy
  have hlast : (x :: Q).getLast? = some r := by
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil x Q), List.getLast_cons hQ_ne]
    simpa [List.getLast?_eq_some_getLast hQ_ne] using hQ.last_eq
  have hlast_notM : ∀ h : pathEdges (x :: Q) ≠ [], (pathEdges (x :: Q)).getLast h ∉ M := by
    intro hne hm
    have hneQ : pathEdges Q ≠ [] := pathEdges_ne_nil_of_two_le hQ_len2
    rw [pathEdges_cons_getLast_pl x Q hne hneQ] at hm
    have heq_not : (pathEdges Q).getLast hneQ ∈ M.erase s(x, mate M x) := by
      refine Finset.mem_erase.mpr ⟨?_, hm⟩
      intro heq
      have hx_mem_last : x ∈ (pathEdges Q).getLast hneQ := by
        rw [heq]; exact Sym2.mem_mk_left _ _
      exact hx_not_Q (mem_of_mem_pathEdges (List.getLast_mem hneQ) hx_mem_last)
    exact hQ.last_edge_not_mem hneQ heq_not
  refine ⟨by omega, by simp [hQ.length_eq], List.nodup_cons.mpr ⟨hx_not_Q, hQ.nodup⟩,
    hchain, ?_, rfl, hlast, hlast_notM, ?_⟩
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hvQ
    · exact hx
    · exact ((mem_MVerts_erase_iff hM hx).mp (hQ.verts_sub v hvQ)).1
  · intro u hu v hv huv
    have h_not_x : ∀ a ∈ x :: Q, ∀ b ∈ x :: Q, s(a, b) ∈ M → a ≠ x := by
      intro a _ b hb hab hax
      subst hax
      have hbm : b = mate M a := ((mate_eq_iff hM).mp hab).2.symm
      rcases List.mem_cons.mp hb with rfl | hbQ
      · exact mate_ne hM hx hbm.symm
      · exact hmx_not_Q (hbm ▸ hbQ)
    have hu_ne : u ≠ x := h_not_x u hu v hv huv
    have hv_ne : v ≠ x := h_not_x v hv u hu (Sym2.eq_swap ▸ huv)
    have huQ : u ∈ Q := (List.mem_cons.mp hu).resolve_left hu_ne
    have hvQ : v ∈ Q := (List.mem_cons.mp hv).resolve_left hv_ne
    have huv' : s(u, v) ∈ M.erase s(x, mate M x) := by
      refine Finset.mem_erase.mpr ⟨?_, huv⟩
      intro heq
      have hx_in : x ∈ s(u, v) := by rw [heq]; exact Sym2.mem_mk_left _ _
      rcases Sym2.mem_iff.mp hx_in with rfl | rfl
      · exact hu_ne rfl
      · exact hv_ne rfl
    exact mem_pathEdges_of_tail x (hQ.matching_edges_in u huQ v hvQ huv')

/-- Lemma 6.2 (Repair L4a): Lifting a `(v', M)`-path of length `ℓ` to a `(v, M)`-path
    of length `ℓ + 1` when `v` has no neighbor in `V(M \ {vv'})`. -/
lemma xmPath_lift_from_mate {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)}
    {v r : V} {ℓ : ℕ} {Q : List V}
    (hM : IsMatchingSet G M) (hv : v ∈ MVerts M)
    (hno : ∀ u ∈ MVerts (M.erase s(v, mate M v)), ¬ G.Adj v u)
    (hQ : IsXMPath G M (mate M v) r ℓ Q) :
    IsXMPath G M v r (ℓ + 1) (v :: Q) := by
  have hQ_len2 : 2 ≤ Q.length := by have := hQ.len_pos; have := hQ.length_eq; omega
  have hQ_ne : Q ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hv_not_Q : v ∉ Q := by
    intro hvQ
    have hmv_Q : mate M v ∈ Q := hQ.head_mem
    have hed : s(mate M v, v) ∈ pathEdges Q :=
      hQ.matching_edges_in (mate M v) hmv_Q v hvQ (Sym2.eq_swap ▸ mate_spec hv)
    obtain ⟨rest, hQ_eq⟩ := mem_pathEdges_endpoints hQ.nodup hQ.head_eq hed
    cases rest with
    | nil =>
      have hneQ : pathEdges Q ≠ [] := pathEdges_ne_nil_of_two_le hQ_len2
      have hlast_e : (pathEdges Q).getLast hneQ = s(mate M v, v) := by
        simp [hQ_eq, pathEdges]
      exact hQ.last_edge_not_mem hneQ (hlast_e ▸ (Sym2.eq_swap ▸ mate_spec hv))
    | cons w rest' =>
      have hch := hQ.chain
      rw [hQ_eq] at hch
      have hvw : G.Adj v w := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch).2).1
      have hnd := hQ.nodup
      rw [hQ_eq] at hnd
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
      have hw_mv : w ∈ MVerts M := hQ.verts_sub w (by rw [hQ_eq]; simp)
      have hw_er : w ∈ MVerts (M.erase s(v, mate M v)) :=
        (mem_MVerts_erase_iff hM hv).mpr ⟨hw_mv, Ne.symm hnd.2.1.1, Ne.symm hnd.1.2.1⟩
      exact hno w hw_er hvw
  have hchain : (v :: Q).IsChain G.Adj := by
    refine List.isChain_cons.mpr ⟨?_, hQ.chain⟩
    intro b hb
    rw [hQ.head_eq, Option.mem_some_iff] at hb
    exact hb ▸ mate_adj hM hv
  have hlast : (v :: Q).getLast? = some r := by
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil v Q), List.getLast_cons hQ_ne]
    simpa [List.getLast?_eq_some_getLast hQ_ne] using hQ.last_eq
  have hlast_notM : ∀ h : pathEdges (v :: Q) ≠ [], (pathEdges (v :: Q)).getLast h ∉ M := by
    intro hne
    have hneQ : pathEdges Q ≠ [] := pathEdges_ne_nil_of_two_le hQ_len2
    rw [pathEdges_cons_getLast_pl v Q hne hneQ]
    exact hQ.last_edge_not_mem hneQ
  refine ⟨by omega, by simp [hQ.length_eq], List.nodup_cons.mpr ⟨hv_not_Q, hQ.nodup⟩,
    hchain, ?_, rfl, hlast, hlast_notM, ?_⟩
  · intro u hu
    rcases List.mem_cons.mp hu with rfl | huQ
    · exact hv
    · exact hQ.verts_sub u huQ
  · intro a ha b hb hab
    have hm_head : s(v, mate M v) ∈ pathEdges (v :: Q) := by
      obtain ⟨b0, t0, hQ_eq⟩ : ∃ b0 t0, Q = b0 :: t0 := by
        match Q, hQ_ne with
        | b0 :: t0, _ => exact ⟨b0, t0, rfl⟩
      have hb0 : b0 = mate M v := by
        have := hQ.head_eq
        rw [hQ_eq] at this
        simpa using this
      subst hb0
      simp only [hQ_eq, pathEdges, List.mem_cons, true_or]
    rcases List.mem_cons.mp ha with rfl | haQ <;> rcases List.mem_cons.mp hb with rfl | hbQ
    · exact False.elim (G.loopless.irrefl _ (G.mem_edgeSet.mp (hM.1 _ hab)))
    · rw [← ((mate_eq_iff hM).mp hab).2]
      exact hm_head
    · have hbm : a = mate M b := ((mate_eq_iff hM).mp (Sym2.eq_swap ▸ hab)).2.symm
      rw [hbm, Sym2.eq_swap]
      exact hm_head
    · exact mem_pathEdges_of_tail v (hQ.matching_edges_in a haQ b hbQ hab)

/-- Lemma 6.3(1) (Per-edge form): If `v` has no neighbor in `V(M \ {vv'})`, then `v'`
    has a neighbor on every edge `e ∈ M \ {vv'}`. -/
lemma mate_has_nbr_of_isolated_edge {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)}
    {v : V} (hM : IsMatchingSet G M) (hS : IsStrongCliqueSet G M) (hv : v ∈ MVerts M)
    (hno : ∀ u ∈ MVerts (M.erase s(v, mate M v)), ¬ G.Adj v u)
    {e : Sym2 V} (he : e ∈ M.erase s(v, mate M v)) :
    ∃ u ∈ e, G.Adj (mate M v) u := by
  have he_m : e ∈ M := Finset.mem_of_mem_erase he
  have he_ne : e ≠ s(v, mate M v) := (Finset.mem_erase.mp he).1
  let w := e.out.1
  have hw_e : w ∈ e := Sym2.out_fst_mem e
  have hw_mv : w ∈ MVerts M := mem_MVerts_iff.mpr ⟨e, he_m, hw_e⟩
  have hw_er : w ∈ MVerts (M.erase s(v, mate M v)) := mem_MVerts_iff.mpr ⟨e, he, hw_e⟩
  have he_eq : e = s(w, mate M w) := by
    obtain ⟨w', hw'⟩ := Sym2.mem_iff_exists.mp hw_e
    rw [hw', ((mate_eq_iff hM).mp (hw' ▸ he_m)).2]
  have hw'_er : mate M w ∈ MVerts (M.erase s(v, mate M v)) := by
    refine mem_MVerts_iff.mpr ⟨e, he, ?_⟩
    rw [he_eq]; exact Sym2.mem_mk_right _ _
  rcases strongAdj_matching_edges hM hS hv hw_mv (he_eq ▸ he_ne.symm) with h | h | h | h
  · exact absurd h (hno w hw_er)
  · exact absurd h (hno (mate M w) hw'_er)
  · exact ⟨w, hw_e, h⟩
  · exact ⟨mate M w, by rw [he_eq]; exact Sym2.mem_mk_right _ _, h⟩

/-- Lemma 6.3(2) (Existential form): If `2 ≤ M.card` and `v` has no neighbor in `V(M \ {vv'})`,
    then `v'` has a neighbor in `V(M \ {vv'})`. -/
lemma mate_has_nbr_of_isolated {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)}
    {v : V} (hM : IsMatchingSet G M) (hS : IsStrongCliqueSet G M)
    (hcard : 2 ≤ M.card) (hv : v ∈ MVerts M)
    (hno : ∀ u ∈ MVerts (M.erase s(v, mate M v)), ¬ G.Adj v u) :
    ∃ u ∈ MVerts (M.erase s(v, mate M v)), G.Adj (mate M v) u := by
  have hpos : 0 < (M.erase s(v, mate M v)).card := by
    rw [Finset.card_erase_of_mem (mate_spec hv)]
    omega
  obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
  obtain ⟨u, hu_e, hvu⟩ := mate_has_nbr_of_isolated_edge hM hS hv hno he
  exact ⟨u, mem_MVerts_iff.mpr ⟨e, he, hu_e⟩, hvu⟩

/-! ### 3. CCKP Lemma 4.2 (`lem_path1`, Step 7) & Failure Corollary (`xmPath_failure_cases`, Step 8) -/

private def tag4 {α : Type*} (a b c d : α) : ℕ → α
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

private def tag5 {α : Type*} (a b c d e : α) : ℕ → α
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => e

private lemma edge5_inj {V : Type*} {M : Finset (Sym2 V)}
    {v0 v1 v2 v3 v4 : V}
    (h01 : s(v0, mate M v0) ≠ s(v1, mate M v1)) (h02 : s(v0, mate M v0) ≠ s(v2, mate M v2))
    (h03 : s(v0, mate M v0) ≠ s(v3, mate M v3)) (h04 : s(v0, mate M v0) ≠ s(v4, mate M v4))
    (h12 : s(v1, mate M v1) ≠ s(v2, mate M v2)) (h13 : s(v1, mate M v1) ≠ s(v3, mate M v3))
    (h14 : s(v1, mate M v1) ≠ s(v4, mate M v4)) (h23 : s(v2, mate M v2) ≠ s(v3, mate M v3))
    (h24 : s(v2, mate M v2) ≠ s(v4, mate M v4)) (h34 : s(v3, mate M v3) ≠ s(v4, mate M v4)) :
    ∀ i < 5, ∀ j < 5, i ≠ j →
      tag5 s(v0, mate M v0) s(v1, mate M v1) s(v2, mate M v2) s(v3, mate M v3) s(v4, mate M v4) i ≠
      tag5 s(v0, mate M v0) s(v1, mate M v1) s(v2, mate M v2) s(v3, mate M v3) s(v4, mate M v4) j := by
  intro i hi j hj hne
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hne | exact h01 | exact h02 | exact h03 | exact h04
    | exact h01.symm | exact h12 | exact h13 | exact h14
    | exact h02.symm | exact h12.symm | exact h23 | exact h24
    | exact h03.symm | exact h13.symm | exact h23.symm | exact h34
    | exact h04.symm | exact h14.symm | exact h24.symm | exact h34.symm

private lemma distinct_edge_of_erase {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatchingSet G M) {a b : V} (ha : a ∈ MVerts M)
    (hb : b ∈ MVerts (M.erase s(a, mate M a))) :
    s(a, mate M a) ≠ s(b, mate M b) := by
  obtain ⟨hb_mv, hba, hba'⟩ := (mem_MVerts_erase_iff hM ha).mp hb
  rw [ne_eq, same_edge_iff hM ha hb_mv]
  rintro (h | h)
  · exact hba h.symm
  · exact hba' (by rw [h, mate_mate hM hb_mv])

private lemma distinct_edge_of_specialA {V : Type*} {G : SimpleGraph V} {M' : Finset (Sym2 V)}
    (hM' : IsMatchingSet G M') {y z w : V} (hsp : IsXSpecial G M' y)
    (hz : z ∈ specialA G M' y) (hw : w ∈ specialA G M' y) (hzw : z ≠ w) :
    s(z, mate M' z) ≠ s(w, mate M' w) := by
  have hz_mv := ((mem_MVerts_erase_iff hM' hsp.mem).mp (Finset.mem_filter.mp hz).1).1
  have hw_mv := ((mem_MVerts_erase_iff hM' hsp.mem).mp (Finset.mem_filter.mp hw).1).1
  rw [ne_eq, same_edge_iff hM' hz_mv hw_mv]
  rintro (h | h)
  · exact hzw h
  · exact (specialA_disjoint_mates hM' hsp).1 z hz w hw h

private lemma lem_path1_case1 {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)}
    {x y : V} (hM : IsMatchingSet G M) (hS : IsStrongCliqueSet G M)
    (hx : x ∈ MVerts M) (hy_er : y ∈ MVerts (M.erase s(x, mate M x)))
    (hcard' : 3 ≤ (M.erase s(x, mate M x)).card) (hsp : IsXSpecial G (M.erase s(x, mate M x)) y) :
    ∃ r P, IsXMPath G M x r 3 P := by
  let M' := M.erase s(x, mate M x)
  have hsub : M' ⊆ M := Finset.erase_subset _ _
  have hM' : IsMatchingSet G M' := hM.subset hsub
  have hy_mv : y ∈ MVerts M := ((mem_MVerts_erase_iff hM hx).mp hy_er).1
  have hA : 1 < (specialA G M' y).card := by
    rw [specialA_card hM' hsp]
    dsimp [M']
    omega
  obtain ⟨z, hz, w, hw, hzw⟩ := Finset.one_lt_card.mp hA
  have hz_er := (Finset.mem_filter.mp hz).1
  have hw_er := (Finset.mem_filter.mp hw).1
  have hz_er_M := ((mem_MVerts_erase_iff hM' hy_er).mp hz_er).1
  have hw_er_M := ((mem_MVerts_erase_iff hM' hy_er).mp hw_er).1
  have hz_mv : z ∈ MVerts M := ((mem_MVerts_erase_iff hM hx).mp hz_er_M).1
  have hw_mv : w ∈ MVerts M := ((mem_MVerts_erase_iff hM hx).mp hw_er_M).1
  have hmz_eq : mate M' z = mate M z := mate_of_subset hM hsub hz_er_M
  have hmw_eq : mate M' w = mate M w := mate_of_subset hM hsub hw_er_M
  have hyz : G.Adj y z := (Finset.mem_filter.mp hz).2
  have hzw' : G.Adj (mate M z) (mate M w) := by
    rw [← hmz_eq, ← hmw_eq]; exact hsp.b_clique z hz w hw hzw
  have h01 := distinct_edge_of_erase hM hx hy_er
  have h02 := distinct_edge_of_erase hM hx hz_er_M
  have h03 := distinct_edge_of_erase hM hx hw_er_M
  have h12 : s(y, mate M y) ≠ s(z, mate M z) := by
    rw [← mate_of_subset hM hsub hy_er, ← hmz_eq]; exact distinct_edge_of_erase hM' hy_er hz_er
  have h13 : s(y, mate M y) ≠ s(w, mate M w) := by
    rw [← mate_of_subset hM hsub hy_er, ← hmw_eq]; exact distinct_edge_of_erase hM' hy_er hw_er
  have h23 : s(z, mate M z) ≠ s(w, mate M w) := by
    rw [← hmz_eq, ← hmw_eq]; exact distinct_edge_of_specialA hM' hsp hz hw hzw
  let e := tag4 s(x, mate M x) s(y, mate M y) s(z, mate M z) s(w, mate M w)
  have hedge : ∀ i < 4, ∀ j < 4, i ≠ j → e i ≠ e j := by
    intro i hi j hj hne
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hne | exact h01 | exact h02 | exact h03
      | exact h01.symm | exact h12 | exact h13 | exact h02.symm | exact h12.symm | exact h23
      | exact h03.symm | exact h13.symm | exact h23.symm
  have hmem_sp : ∀ p ∈ [(x, 0), (mate M x, 0), (y, 1), (z, 2), (mate M z, 2), (mate M w, 3)],
      p.1 ∈ MVerts M ∧ p.2 < 4 ∧ s(p.1, mate M p.1) = e p.2 := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hx, by omega, rfl⟩
    · exact ⟨mate_mem_MVerts hx, by omega, by dsimp [e, tag4]; rw [mate_mate hM hx, Sym2.eq_swap]; rfl⟩
    · exact ⟨hy_mv, by omega, rfl⟩
    · exact ⟨hz_mv, by omega, rfl⟩
    · exact ⟨mate_mem_MVerts hz_mv, by omega, by dsimp [e, tag4]; rw [mate_mate hM hz_mv, Sym2.eq_swap]; rfl⟩
    · exact ⟨mate_mem_MVerts hw_mv, by omega, by dsimp [e, tag4]; rw [mate_mate hM hw_mv, Sym2.eq_swap]; rfl⟩
  rcases strongAdj_matching_edges hM hS hx hz_mv h02 with hxz | hxz' | hx'z | hx'z'
  · refine ⟨mate M w, _, mk_xmPath_tagged hM 4 e hedge [(x, 0), (z, 2), (mate M z, 2), (mate M w, 3)]
      (by omega) rfl (List.isChain_cons_cons.mpr ⟨hxz, List.isChain_cons_cons.mpr ⟨mate_adj hM hz_mv,
        List.isChain_cons_cons.mpr ⟨hzw', .singleton _⟩⟩⟩)
      (fun p hp => hmem_sp p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; rcases hp with rfl | rfl | rfl | rfl <;> simp))
      rfl rfl (by simp [adjTagsOnly]) (by simp [lastTwoDiff])⟩
  · refine ⟨y, _, mk_xmPath_tagged hM 4 e hedge [(x, 0), (mate M z, 2), (z, 2), (y, 1)]
      (by omega) rfl (List.isChain_cons_cons.mpr ⟨hxz', List.isChain_cons_cons.mpr ⟨(mate_adj hM hz_mv).symm,
        List.isChain_cons_cons.mpr ⟨hyz.symm, .singleton _⟩⟩⟩)
      (fun p hp => hmem_sp p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; rcases hp with rfl | rfl | rfl | rfl <;> simp))
      rfl rfl (by simp [adjTagsOnly]) (by simp [lastTwoDiff])⟩
  · refine ⟨y, _, mk_xmPath_tagged hM 4 e hedge [(x, 0), (mate M x, 0), (z, 2), (y, 1)]
      (by omega) rfl (List.isChain_cons_cons.mpr ⟨mate_adj hM hx, List.isChain_cons_cons.mpr ⟨hx'z,
        List.isChain_cons_cons.mpr ⟨hyz.symm, .singleton _⟩⟩⟩)
      (fun p hp => hmem_sp p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; rcases hp with rfl | rfl | rfl | rfl <;> simp))
      rfl rfl (by simp [adjTagsOnly]) (by simp [lastTwoDiff])⟩
  · refine ⟨mate M w, _, mk_xmPath_tagged hM 4 e hedge [(x, 0), (mate M x, 0), (mate M z, 2), (mate M w, 3)]
      (by omega) rfl (List.isChain_cons_cons.mpr ⟨mate_adj hM hx, List.isChain_cons_cons.mpr ⟨hx'z',
        List.isChain_cons_cons.mpr ⟨hzw', .singleton _⟩⟩⟩)
      (fun p hp => hmem_sp p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; rcases hp with rfl | rfl | rfl | rfl <;> simp))
      rfl rfl (by simp [adjTagsOnly]) (by simp [lastTwoDiff])⟩

private lemma lem_path1_case2 {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)}
    {x y : V} (hM : IsMatchingSet G M) (hS : IsStrongCliqueSet G M)
    (hx : x ∈ MVerts M) (hy_er : y ∈ MVerts (M.erase s(x, mate M x)))
    (hcard' : 4 ≤ (M.erase s(x, mate M x)).card)
    (hsp : IsXSpecial G (M.erase s(x, mate M x)) (mate M y)) :
    ∃ r P, IsXMPath G M x r 4 P := by
  let M' := M.erase s(x, mate M x)
  have hsub : M' ⊆ M := Finset.erase_subset _ _
  have hM' : IsMatchingSet G M' := hM.subset hsub
  have hy_mv : y ∈ MVerts M := ((mem_MVerts_erase_iff hM hx).mp hy_er).1
  have hy'_eq : mate M' y = mate M y := mate_of_subset hM hsub hy_er
  have hy'_er : mate M y ∈ MVerts M' := by rw [← hy'_eq]; exact mate_mem_MVerts hy_er
  have hy''_eq : mate M' (mate M y) = mate M (mate M y) := mate_of_subset hM hsub hy'_er
  have hA : 2 < (specialA G M' (mate M y)).card := by
    rw [specialA_card hM' hsp]
    dsimp [M']
    omega
  obtain ⟨z', hz', w', hw', r', hr', hzw', hzr', hwr'⟩ := Finset.two_lt_card.mp hA
  have hz'_er := (Finset.mem_filter.mp hz').1
  have hw'_er := (Finset.mem_filter.mp hw').1
  have hr'_er := (Finset.mem_filter.mp hr').1
  have hz'_er_M := ((mem_MVerts_erase_iff hM' hy'_er).mp hz'_er).1
  have hw'_er_M := ((mem_MVerts_erase_iff hM' hy'_er).mp hw'_er).1
  have hr'_er_M := ((mem_MVerts_erase_iff hM' hy'_er).mp hr'_er).1
  have hz'_mv : z' ∈ MVerts M := ((mem_MVerts_erase_iff hM hx).mp hz'_er_M).1
  have hw'_mv : w' ∈ MVerts M := ((mem_MVerts_erase_iff hM hx).mp hw'_er_M).1
  have hr'_mv : r' ∈ MVerts M := ((mem_MVerts_erase_iff hM hx).mp hr'_er_M).1
  have hmz'_eq : mate M' z' = mate M z' := mate_of_subset hM hsub hz'_er_M
  have hmw'_eq : mate M' w' = mate M w' := mate_of_subset hM hsub hw'_er_M
  have hmr'_eq : mate M' r' = mate M r' := mate_of_subset hM hsub hr'_er_M
  let z := mate M z'; let w := mate M w'; let r := mate M r'
  have hz_mv : z ∈ MVerts M := mate_mem_MVerts hz'_mv
  have hw_mv : w ∈ MVerts M := mate_mem_MVerts hw'_mv
  have hr_mv : r ∈ MVerts M := mate_mem_MVerts hr'_mv
  have hzw : G.Adj z w := by dsimp [z, w]; rw [← hmz'_eq, ← hmw'_eq]; exact hsp.b_clique z' hz' w' hw' hzw'
  have hwr : G.Adj w r := by dsimp [w, r]; rw [← hmw'_eq, ← hmr'_eq]; exact hsp.b_clique w' hw' r' hr' hwr'
  have hw'y' : G.Adj w' (mate M y) := (Finset.mem_filter.mp hw').2.symm
  have h01 := distinct_edge_of_erase hM hx hy_er
  have h02' := distinct_edge_of_erase hM hx hz'_er_M
  have h03' := distinct_edge_of_erase hM hx hw'_er_M
  have h04' := distinct_edge_of_erase hM hx hr'_er_M
  have h02 : s(x, mate M x) ≠ s(z, mate M z) := by
    rwa [show s(z, mate M z) = s(z', mate M z') from by dsimp [z]; rw [mate_mate hM hz'_mv, Sym2.eq_swap]]
  have h03 : s(x, mate M x) ≠ s(w, mate M w) := by
    rwa [show s(w, mate M w) = s(w', mate M w') from by dsimp [w]; rw [mate_mate hM hw'_mv, Sym2.eq_swap]]
  have h04 : s(x, mate M x) ≠ s(r, mate M r) := by
    rwa [show s(r, mate M r) = s(r', mate M r') from by dsimp [r]; rw [mate_mate hM hr'_mv, Sym2.eq_swap]]
  have h12 : s(y, mate M y) ≠ s(z, mate M z) := by
    rw [show s(y, mate M y) = s(mate M y, mate M' (mate M y)) from by
        rw [hy''_eq, mate_mate hM hy_mv, Sym2.eq_swap],
      show s(z, mate M z) = s(z', mate M' z') from by dsimp [z]; rw [hmz'_eq, mate_mate hM hz'_mv, Sym2.eq_swap]]
    exact distinct_edge_of_erase hM' hy'_er hz'_er
  have h13 : s(y, mate M y) ≠ s(w, mate M w) := by
    rw [show s(y, mate M y) = s(mate M y, mate M' (mate M y)) from by
        rw [hy''_eq, mate_mate hM hy_mv, Sym2.eq_swap],
      show s(w, mate M w) = s(w', mate M' w') from by dsimp [w]; rw [hmw'_eq, mate_mate hM hw'_mv, Sym2.eq_swap]]
    exact distinct_edge_of_erase hM' hy'_er hw'_er
  have h14 : s(y, mate M y) ≠ s(r, mate M r) := by
    rw [show s(y, mate M y) = s(mate M y, mate M' (mate M y)) from by
        rw [hy''_eq, mate_mate hM hy_mv, Sym2.eq_swap],
      show s(r, mate M r) = s(r', mate M' r') from by dsimp [r]; rw [hmr'_eq, mate_mate hM hr'_mv, Sym2.eq_swap]]
    exact distinct_edge_of_erase hM' hy'_er hr'_er
  have h23 : s(z, mate M z) ≠ s(w, mate M w) := by
    rw [show s(z, mate M z) = s(z', mate M' z') from by dsimp [z]; rw [hmz'_eq, mate_mate hM hz'_mv, Sym2.eq_swap],
      show s(w, mate M w) = s(w', mate M' w') from by dsimp [w]; rw [hmw'_eq, mate_mate hM hw'_mv, Sym2.eq_swap]]
    exact distinct_edge_of_specialA hM' hsp hz' hw' hzw'
  have h24 : s(z, mate M z) ≠ s(r, mate M r) := by
    rw [show s(z, mate M z) = s(z', mate M' z') from by dsimp [z]; rw [hmz'_eq, mate_mate hM hz'_mv, Sym2.eq_swap],
      show s(r, mate M r) = s(r', mate M' r') from by dsimp [r]; rw [hmr'_eq, mate_mate hM hr'_mv, Sym2.eq_swap]]
    exact distinct_edge_of_specialA hM' hsp hz' hr' hzr'
  have h34 : s(w, mate M w) ≠ s(r, mate M r) := by
    rw [show s(w, mate M w) = s(w', mate M' w') from by dsimp [w]; rw [hmw'_eq, mate_mate hM hw'_mv, Sym2.eq_swap],
      show s(r, mate M r) = s(r', mate M' r') from by dsimp [r]; rw [hmr'_eq, mate_mate hM hr'_mv, Sym2.eq_swap]]
    exact distinct_edge_of_specialA hM' hsp hw' hr' hwr'
  let e := tag5 s(x, mate M x) s(y, mate M y) s(z, mate M z) s(w, mate M w) s(r, mate M r)
  have hedge : ∀ i < 5, ∀ j < 5, i ≠ j → e i ≠ e j :=
    edge5_inj h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
  have hmem_sp : ∀ p ∈ [(x, 0), (mate M x, 0), (mate M y, 1), (z, 2), (z', 2),
      (w, 3), (w', 3), (r, 4)], p.1 ∈ MVerts M ∧ p.2 < 5 ∧ s(p.1, mate M p.1) = e p.2 := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hx, by omega, rfl⟩
    · exact ⟨mate_mem_MVerts hx, by omega, by dsimp [e, tag5]; rw [mate_mate hM hx, Sym2.eq_swap]; rfl⟩
    · exact ⟨mate_mem_MVerts hy_mv, by omega, by dsimp [e, tag5]; rw [mate_mate hM hy_mv, Sym2.eq_swap]; rfl⟩
    · exact ⟨hz_mv, by omega, rfl⟩
    · exact ⟨hz'_mv, by omega, by dsimp [e, tag5, z]; rw [mate_mate hM hz'_mv, Sym2.eq_swap]; rfl⟩
    · exact ⟨hw_mv, by omega, rfl⟩
    · exact ⟨hw'_mv, by omega, by dsimp [e, tag5, w]; rw [mate_mate hM hw'_mv, Sym2.eq_swap]; rfl⟩
    · exact ⟨hr_mv, by omega, rfl⟩
  have hz'z : mate M z = z' := mate_mate hM hz'_mv
  rcases strongAdj_matching_edges hM hS hx hz_mv h02 with hxz | hxz' | hx'z | hx'z'
  · refine ⟨mate M y, _, mk_xmPath_tagged hM 5 e hedge [(x, 0), (z, 2), (w, 3), (w', 3), (mate M y, 1)]
      (by omega) rfl (List.isChain_cons_cons.mpr ⟨hxz, List.isChain_cons_cons.mpr ⟨hzw,
        List.isChain_cons_cons.mpr ⟨(mate_adj hM hw'_mv).symm,
        List.isChain_cons_cons.mpr ⟨hw'y', .singleton _⟩⟩⟩⟩)
      (fun p hp => hmem_sp p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp))
      rfl rfl (by simp [adjTagsOnly]) (by simp [lastTwoDiff])⟩
  · refine ⟨r, _, mk_xmPath_tagged hM 5 e hedge [(x, 0), (z', 2), (z, 2), (w, 3), (r, 4)]
      (by omega) rfl (List.isChain_cons_cons.mpr ⟨hz'z ▸ hxz', List.isChain_cons_cons.mpr ⟨mate_adj hM hz'_mv,
        List.isChain_cons_cons.mpr ⟨hzw, List.isChain_cons_cons.mpr ⟨hwr, .singleton _⟩⟩⟩⟩)
      (fun p hp => hmem_sp p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp))
      rfl rfl (by simp [adjTagsOnly]) (by simp [lastTwoDiff])⟩
  · refine ⟨r, _, mk_xmPath_tagged hM 5 e hedge [(x, 0), (mate M x, 0), (z, 2), (w, 3), (r, 4)]
      (by omega) rfl (List.isChain_cons_cons.mpr ⟨mate_adj hM hx, List.isChain_cons_cons.mpr ⟨hx'z,
        List.isChain_cons_cons.mpr ⟨hzw, List.isChain_cons_cons.mpr ⟨hwr, .singleton _⟩⟩⟩⟩)
      (fun p hp => hmem_sp p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp))
      rfl rfl (by simp [adjTagsOnly]) (by simp [lastTwoDiff])⟩
  · refine ⟨w, _, mk_xmPath_tagged hM 5 e hedge [(x, 0), (mate M x, 0), (z', 2), (z, 2), (w, 3)]
      (by omega) rfl (List.isChain_cons_cons.mpr ⟨mate_adj hM hx, List.isChain_cons_cons.mpr ⟨hz'z ▸ hx'z',
        List.isChain_cons_cons.mpr ⟨mate_adj hM hz'_mv,
        List.isChain_cons_cons.mpr ⟨hzw, .singleton _⟩⟩⟩⟩)
      (fun p hp => hmem_sp p (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp))
      rfl rfl (by simp [adjTagsOnly]) (by simp [lastTwoDiff])⟩

/-- Lemma 7.1 (CCKP Lemma 4.2, `lem:path1`): If `2 ≤ |M|`, `M` is not `x`-special, and
    `x` has a neighbor in `V(M \ {xx'})`, then `(x, M)`-paths exist of every length `1 ≤ ℓ ≤ |M| - 1`. -/
theorem lem_path1 {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)} {x : V} {ℓ : ℕ}
    (hM : IsMatchingSet G M) (hS : IsStrongCliqueSet G M)
    (hcard : 2 ≤ M.card) (hx : x ∈ MVerts M)
    (hnsp : ¬ IsXSpecial G M x)
    (hnbr : ∃ y ∈ MVerts (M.erase s(x, mate M x)), G.Adj x y)
    (hℓ1 : 1 ≤ ℓ) (hℓm : ℓ ≤ M.card - 1) :
    ∃ r P, IsXMPath G M x r ℓ P := by
  induction ℓ using Nat.strong_induction_on generalizing M x with
  | h ℓ ih =>
    obtain ⟨y, hy_er, hxy⟩ := hnbr
    rcases (by omega : ℓ = 1 ∨ ℓ = 2 ∨ 3 ≤ ℓ) with rfl | rfl | h3ℓ
    · have hy_mv : y ∈ MVerts M := ((mem_MVerts_erase_iff hM hx).mp hy_er).1
      have hy_ne := ((mem_MVerts_erase_iff hM hx).mp hy_er).2
      have hxy_notM : s(x, y) ∉ M := fun hm =>
        hy_ne.2 (((mate_eq_iff hM).mp hm).2.symm)
      refine ⟨y, [x, y], {
        len_pos := le_rfl
        length_eq := rfl
        nodup := by simp [hy_ne.1.symm]
        chain := List.isChain_cons_cons.mpr ⟨hxy, .singleton y⟩
        verts_sub := by
          intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl <;> [exact hx; exact hy_mv]
        head_eq := rfl
        last_eq := rfl
        last_edge_not_mem := by intro _; simpa [pathEdges] using hxy_notM
        matching_edges_in := by
          intro u hu v hv huv
          have hdiag : ∀ w, s(w, w) ∉ M := fun w hw => G.loopless.irrefl w (G.mem_edgeSet.mp (hM.1 _ hw))
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact absurd huv (hdiag _)
          · exact absurd huv hxy_notM
          · exact absurd (Sym2.eq_swap ▸ huv) hxy_notM
          · exact absurd huv (hdiag _)
      }⟩
    · have h3M : 3 ≤ M.card := by omega
      by_contra hno
      exact hnsp ((obs41_a hM hS h3M hx).mp hno)
    · let M' := M.erase s(x, mate M x)
      have hsub : M' ⊆ M := Finset.erase_subset _ _
      have hM' : IsMatchingSet G M' := hM.subset hsub
      have hS' : IsStrongCliqueSet G M' := hS.subset hsub
      have hcard' : M'.card = M.card - 1 := Finset.card_erase_of_mem (mate_spec hx)
      by_cases hex1 : ∃ r Q, IsXMPath G M' y r (ℓ - 1) Q
      · obtain ⟨r, Q, hQ⟩ := hex1
        have hpath := xmPath_prepend_nonM hM hx hy_er hxy hQ
        rw [show ℓ - 1 + 1 = ℓ by omega] at hpath
        exact ⟨r, x :: Q, hpath⟩
      · by_cases hsp_y : IsXSpecial G M' y
        · have h_eq3 : ℓ = 3 := by
            by_contra hne3
            exact hex1 (obs41_b hM' (by omega) hsp_y (by omega) (by omega) (by omega))
          subst h_eq3
          exact lem_path1_case1 hM hS hx hy_er (by change 3 ≤ M'.card; omega) hsp_y
        · by_cases hy_nbr : ∃ z ∈ MVerts (M'.erase s(y, mate M' y)), G.Adj y z
          · exact absurd (ih (ℓ - 1) (by omega) hM' hS' (by omega) hy_er hsp_y hy_nbr
              (by omega) (by omega)) hex1
          · push Not at hy_nbr
            have hy'_nbr := mate_has_nbr_of_isolated hM' hS' (by omega) hy_er hy_nbr
            have hy_edge_eq : s(y, mate M' y) = s(mate M' y, mate M' (mate M' y)) := by
              rw [mate_mate hM' hy_er, Sym2.eq_swap]
            rw [hy_edge_eq] at hy'_nbr
            have hno2 : ¬ ∃ r Q, IsXMPath G M' (mate M' y) r (ℓ - 2) Q := by
              rintro ⟨r, Q, hQ⟩
              have hlift := xmPath_lift_from_mate hM' hy_er hy_nbr hQ
              rw [show ℓ - 2 + 1 = ℓ - 1 by omega] at hlift
              exact hex1 ⟨r, y :: Q, hlift⟩
            have hsp_y' : IsXSpecial G M' (mate M' y) := by
              by_contra hnsp_y'
              exact hno2 (ih (ℓ - 2) (by omega) hM' hS' (by omega) (mate_mem_MVerts hy_er)
                hnsp_y' hy'_nbr (by omega) (by omega))
            have h_eq4 : ℓ = 4 := by
              by_contra hne4
              exact hno2 (obs41_b hM' (by omega) hsp_y' (by omega) (by omega) (by omega))
            subst h_eq4
            have hy'_eq : mate M' y = mate M y := mate_of_subset hM hsub hy_er
            rw [hy'_eq] at hsp_y'
            exact lem_path1_case2 hM hS hx hy_er (by change 4 ≤ M'.card; omega) hsp_y'

/-- Corollary 8.1 (`xmPath_failure_cases`, Repair L4a bundled): Three-case dichotomy
    when no `(v, M*)`-path of length `L` (`1 ≤ L ≤ |M*| - 1`, `3 ≤ |M*|`) exists. -/
theorem xmPath_failure_cases {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)}
    {v : V} {L : ℕ}
    (hM : IsMatchingSet G M) (hS : IsStrongCliqueSet G M)
    (hcard : 3 ≤ M.card) (hv : v ∈ MVerts M)
    (hL1 : 1 ≤ L) (hLm : L ≤ M.card - 1)
    (hno : ¬ ∃ r P, IsXMPath G M v r L P) :
    (L = 1 ∧ ∀ u ∈ MVerts (M.erase s(v, mate M v)), ¬ G.Adj v u) ∨
    (L = 2 ∧ IsXSpecial G M v) ∨
    (L = 3 ∧ IsXSpecial G M (mate M v)) := by
  by_cases hnbr : ∃ u ∈ MVerts (M.erase s(v, mate M v)), G.Adj v u
  · have hsp : IsXSpecial G M v := by
      by_contra hnsp
      exact hno (lem_path1 hM hS (by omega) hv hnsp hnbr hL1 hLm)
    have hL2 : L = 2 := by
      by_contra hne2
      exact hno (obs41_b hM hcard hsp hL1 (by omega) hne2)
    exact Or.inr (Or.inl ⟨hL2, hsp⟩)
  · push Not at hnbr
    rcases Nat.eq_or_lt_of_le hL1 with rfl | hL_gt
    · exact Or.inl ⟨rfl, hnbr⟩
    · have hnbr' := mate_has_nbr_of_isolated hM hS (by omega) hv hnbr
      have hv_edge_eq : s(v, mate M v) = s(mate M v, mate M (mate M v)) := by
        rw [mate_mate hM hv, Sym2.eq_swap]
      rw [hv_edge_eq] at hnbr'
      have hno' : ¬ ∃ r Q, IsXMPath G M (mate M v) r (L - 1) Q := by
        rintro ⟨r, Q, hQ⟩
        have hlift := xmPath_lift_from_mate hM hv hnbr hQ
        rw [show L - 1 + 1 = L by omega] at hlift
        exact hno ⟨r, v :: Q, hlift⟩
      have hsp' : IsXSpecial G M (mate M v) := by
        by_contra hnsp'
        exact hno' (lem_path1 hM hS (by omega) (mate_mem_MVerts hv) hnsp' hnbr'
          (by omega) (by omega))
      have hL3 : L = 3 := by
        by_contra hne3
        have hL1_eq2 : L - 1 ≠ 2 := by omega
        exact hno' (obs41_b hM hcard hsp' (by omega) (by omega) hL1_eq2)
      exact Or.inr (Or.inr ⟨hL3, hsp'⟩)

#print axioms xmPath_prepend_nonM
#print axioms xmPath_lift_from_mate
#print axioms mate_has_nbr_of_isolated_edge
#print axioms mate_has_nbr_of_isolated
#print axioms lem_path1
#print axioms xmPath_failure_cases

end CCKP43
