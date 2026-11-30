module

public import KGen.CCKP43M.Special_B

/-
  `CCKP43/PathLemma.lean`: Path-prepending (`xmPath_prepend_nonM`), mate-lifting helper
  (`xmPath_lift_from_mate`, Repair L4a), isolated-endpoint mate neighbor
  (`mate_has_nbr_of_isolated_edge`, `mate_has_nbr_of_isolated`), CCKP Lemma 4.2 (`lem_path1`),
  and the 3-case Failure Corollary (`xmPath_failure_cases`).
-/

namespace KGen.CCKP43M

open scoped Classical
open SimpleGraph

@[expose] public section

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

def adjTagsOnly : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => ((b :: t).all (· != a) || (a == b && t.all (· != a))) && adjTagsOnly (b :: t)

def lastTwoDiff : List ℕ → Bool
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

lemma mk_xmPath_tagged {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)}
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


end

end KGen.CCKP43M
