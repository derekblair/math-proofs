module

public import KGLow.Woodall_OpenSeg

/-!
  #4c `KGLow.Woodall_VineExist`: `$P$-paths`, vines, and existence of a vine in Case A
  (`r ≤ ℓ`, `PROOF_R1.md` §2.5, Case A step 1).
-/

namespace KGLow

open SimpleGraph

@[expose] public section

/-- A `$P$-path`: simple path from `P[a]` to `P[b]` (`a < b < P.length`) whose internal vertices
`int` lie outside `P`. Stored via its half-open form `P[a] :: int`. -/
structure PPath {W : Type*} (F : SimpleGraph W) (P : List W) where
  a : ℕ
  b : ℕ
  int : List W
  ha_lt_b : a < b
  hb_lt : b < P.length
  hint_nd : int.Nodup
  hint_out : ∀ w ∈ int, w ∉ P
  hopen : IsOpenWalk F (P[a]'(by omega)) (P[b]'(hb_lt)) (P[a]'(by omega) :: int)

/-- Reversed half-open walk `P[b] :: Q.int.reverse` from `P[b]` to `P[a]` (excluding `P[a]`). -/
def PPath.openRev {W : Type*} {F : SimpleGraph W} {P : List W} (Q : PPath F P) : List W :=
  P[Q.b]'Q.hb_lt :: Q.int.reverse

lemma PPath.openFwd_nodup {W : Type*} {F : SimpleGraph W} {P : List W} (Q : PPath F P) :
    (P[Q.a]'(by have := Q.ha_lt_b; have := Q.hb_lt; omega) :: Q.int).Nodup :=
  List.nodup_cons.mpr ⟨fun h => Q.hint_out _ h (List.getElem_mem _), Q.hint_nd⟩

lemma PPath.openRev_nodup {W : Type*} {F : SimpleGraph W} {P : List W} (Q : PPath F P) :
    Q.openRev.Nodup :=
  List.nodup_cons.mpr
    ⟨fun h => Q.hint_out _ (List.mem_reverse.mp h) (List.getElem_mem _), List.nodup_reverse.mpr Q.hint_nd⟩

lemma PPath.full_isChain {W : Type*} {F : SimpleGraph W} {P : List W} (Q : PPath F P) :
    ((P[Q.a]'(by have := Q.ha_lt_b; have := Q.hb_lt; omega) :: Q.int) ++ [P[Q.b]'Q.hb_lt]).IsChain F.Adj := by
  rcases Q.hopen with ⟨hc, ⟨hnil, _⟩ | ⟨hne, _, hl⟩⟩
  · exact absurd hnil (List.cons_ne_nil _ _)
  · exact hc.append (List.isChain_singleton _) fun x hx y hy => by
      rw [List.getLast?_eq_some_getLast hne, Option.mem_some_iff] at hx
      rw [List.head?_cons, Option.mem_some_iff] at hy
      subst hx; subst hy; exact hl

lemma PPath.openRev_isOpenWalk {W : Type*} {F : SimpleGraph W} {P : List W} (Q : PPath F P) :
    IsOpenWalk F (P[Q.b]'Q.hb_lt) (P[Q.a]'(by have := Q.ha_lt_b; have := Q.hb_lt; omega)) Q.openRev := by
  let u := P[Q.a]'(by have := Q.ha_lt_b; have := Q.hb_lt; omega)
  let v := P[Q.b]'Q.hb_lt
  have hrev := isChain_reverse_symm F Q.full_isChain
  have hrev_eq : ((u :: Q.int) ++ [v]).reverse = (v :: Q.int.reverse) ++ [u] := by
    simp [List.reverse_append, List.reverse_cons]
  rw [hrev_eq] at hrev
  have hdrop := hrev.dropLast
  rw [List.dropLast_concat] at hdrop
  refine ⟨hdrop, Or.inr ⟨List.cons_ne_nil _ _, rfl, ?_⟩⟩
  have hne_r : (v :: Q.int.reverse) ≠ [] := List.cons_ne_nil _ _
  have hlast := List.isChain_iff_getElem.mp hrev ((v :: Q.int.reverse).length - 1) (by simp)
  dsimp only [PPath.openRev]
  rw [List.getLast_eq_getElem hne_r]
  have hg1 : ((v :: Q.int.reverse) ++ [u])[(v :: Q.int.reverse).length - 1]'(by simp) =
      (v :: Q.int.reverse)[(v :: Q.int.reverse).length - 1] :=
    List.getElem_append_left (by simp)
  have hg2 : ((v :: Q.int.reverse) ++ [u])[(v :: Q.int.reverse).length - 1 + 1]'(by simp) = u := by
    have hidx : (v :: Q.int.reverse).length - 1 + 1 = (v :: Q.int.reverse).length := by simp
    have hpeq : ((v :: Q.int.reverse) ++ [u])[(v :: Q.int.reverse).length - 1 + 1]'(by simp) =
        ((v :: Q.int.reverse) ++ [u])[(v :: Q.int.reverse).length]'(by simp) := by congr 1
    rw [hpeq, List.getElem_append_right (le_refl _)]
    simp
  rw [hg1, hg2] at hlast
  exact hlast

/-- Construct a `PPath` from a simple path list `L` whose endpoints are `P[a]` and `P[b]`
(`a < b < P.length`) and whose interior avoids `P`. -/
lemma ppath_of_simple_list {W : Type*} {F : SimpleGraph W} {P L : List W}
    {a b : ℕ} (hab : a < b) (hb : b < P.length) (hL_len : 2 ≤ L.length)
    (hL_nd : L.Nodup) (hL_ch : L.IsChain F.Adj)
    (hL0 : L[0]'(by omega) = P[a]'(by omega))
    (hLb : L[L.length - 1]'(by omega) = P[b]'hb)
    (hL_int : ∀ i (hi : i < L.length), 0 < i → i + 1 < L.length → L[i] ∉ P) :
    ∃ Q : PPath F P, Q.a = a ∧ Q.b = b := by
  have hL_ne : L ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hL_ne
  have hxs_ne : xs ≠ [] := by simp only [List.length_cons] at hL_len; exact List.ne_nil_of_length_pos (by omega)
  let int := xs.dropLast
  have hdl_eq : (x :: xs).dropLast = x :: int := List.dropLast_cons_of_ne_nil hxs_ne
  have hdl_nd : (x :: xs).dropLast.Nodup := (List.dropLast_sublist _).nodup hL_nd
  have hdl_ch : (x :: xs).dropLast.IsChain F.Adj := hL_ch.dropLast
  have hdl_len : (x :: xs).dropLast.length = (x :: xs).length - 1 := List.length_dropLast
  have hdl_ne : (x :: xs).dropLast ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlast_adj : F.Adj ((x :: xs).dropLast.getLast hdl_ne) (P[b]'hb) := by
    rw [List.getLast_eq_getElem hdl_ne, List.getElem_dropLast (by omega), ← hLb]
    have hidx : (x :: xs).dropLast.length - 1 + 1 = (x :: xs).length - 1 := by omega
    have hadj := List.isChain_iff_getElem.mp hL_ch ((x :: xs).dropLast.length - 1) (by omega)
    have hweq : (x :: xs)[(x :: xs).dropLast.length - 1 + 1]'(by omega) =
        (x :: xs)[(x :: xs).length - 1]'(by omega) := by congr 1
    exact hweq ▸ hadj
  have hx_eq : x = P[a]'(by omega) := by simpa using hL0
  have hopen : IsOpenWalk F (P[a]'(by omega)) (P[b]'hb) (P[a]'(by omega) :: int) := by
    rw [← hx_eq, ← hdl_eq]
    exact ⟨hdl_ch, Or.inr ⟨hdl_ne, by rw [List.head_eq_getElem_zero, List.getElem_dropLast]; rfl, hlast_adj⟩⟩
  have hint_nd : int.Nodup := by
    rw [hdl_eq] at hdl_nd; exact (List.nodup_cons.mp hdl_nd).2
  have hint_out : ∀ w ∈ int, w ∉ P := by
    intro w hw
    rw [List.mem_iff_getElem] at hw
    rcases hw with ⟨i, hi, rfl⟩
    simp only [int, List.length_dropLast] at hi
    rw [List.getElem_dropLast (by omega)]
    exact hL_int (i + 1) (by simp; omega) (by omega) (by simp; omega)
  exact ⟨⟨a, b, int, hab, hb, hint_nd, hint_out, hopen⟩, rfl, rfl⟩

/-- Construct a `PPath` from a walk list `(P[a] :: mid ++ [P[b]])` with `∀ w ∈ mid, w ∉ P` by
taking `Walk.bypass` via `listToWalk`. -/
lemma ppath_of_mid_chain {W : Type*} {F : SimpleGraph W} {P : List W} (hP : IsPathList F P)
    {a b : ℕ} (hab : a < b) (hb : b < P.length) (mid : List W)
    (hmid_out : ∀ w ∈ mid, w ∉ P)
    (hch : (P[a]'(by omega) :: (mid ++ [P[b]'hb])).IsChain F.Adj) :
    ∃ Q : PPath F P, Q.a = a ∧ Q.b = b := by
  classical
  let pa := P[a]'(by omega)
  let pb := P[b]'hb
  have hne_end : pa ≠ pb := fun h => by have := (hP.2.1.getElem_inj_iff).mp h; omega
  have hend : listEnd pa (mid ++ [pb]) = pb := by
    rw [listEnd_eq_getLast pa (mid ++ [pb])]
    rw [List.getLast_cons (List.append_ne_nil_of_right_ne_nil mid (List.cons_ne_nil _ _))]
    exact List.getLast_concat
  let w := listToWalk pa (mid ++ [pb]) hch
  let q := w.bypass
  have hq_nd : q.support.Nodup := w.bypass_isPath.support_nodup
  have hq_ch : q.support.IsChain F.Adj := walk_support_isChain q
  have hq_len : 2 ≤ q.support.length := by
    rw [SimpleGraph.Walk.length_support]
    have hpos_aux : ∀ {u v : W} (p : F.Walk u v), u ≠ v → 0 < p.length := fun p h => by
      cases p with
      | nil => exact absurd rfl h
      | cons _ _ => simp
    have hq_pos : 0 < q.length := hpos_aux q fun heq => hne_end (heq.trans hend)
    omega
  have hq0 : q.support[0]'(by omega) = pa := by
    rw [← List.head_eq_getElem_zero (List.ne_nil_of_length_pos (by omega))]
    exact SimpleGraph.Walk.head_support q
  have hqb : q.support[q.support.length - 1]'(by omega) = pb := by
    rw [← List.getLast_eq_getElem (List.ne_nil_of_length_pos (by omega))]
    rw [SimpleGraph.Walk.getLast_support q]; exact hend
  have hq_int : ∀ i (hi : i < q.support.length), 0 < i → i + 1 < q.support.length → q.support[i] ∉ P := by
    intro i hi hi0 hi1 hmem
    have hsub : q.support[i] ∈ w.support :=
      w.support_bypass_subset_support (show q.support[i] ∈ w.bypass.support from List.getElem_mem hi)
    rw [listToWalk_support] at hsub
    rcases List.mem_cons.mp hsub with hEq0 | htail
    · have := (hq_nd.getElem_inj_iff).mp (hEq0.trans hq0.symm); omega
    · rcases List.mem_append.mp htail with hmid | hlast
      · exact hmid_out _ hmid hmem
      · rw [List.mem_singleton] at hlast
        have := (hq_nd.getElem_inj_iff).mp (hlast.trans hqb.symm); omega
  exact ppath_of_simple_list hab hb hq_len hq_nd hq_ch hq0 hqb hq_int

/-- Extract a `PPath` bridging across `bstar` from any simple path list `L` joining `P[0]` to
`P[P.length - 1]` and avoiding `P[bstar]`. -/
private lemma extract_ppath_of_avoiding_path {W : Type*} {F : SimpleGraph W} {P : List W}
    (hP : IsPathList F P) {bstar : ℕ} (hb_lo : 1 ≤ bstar) (hb_hi : bstar + 2 < P.length)
    {L : List W} (hL_nd : L.Nodup) (hL_ch : L.IsChain F.Adj) (hL_ne : L ≠ [])
    (hL0 : L[0]'(List.length_pos_of_ne_nil hL_ne) = P[0]'(by omega))
    (hLE : L[L.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hL_ne) Nat.one_pos) =
      P[P.length - 1]'(by omega))
    (hL_out : P[bstar]'(by omega) ∉ L) :
    ∃ Q : PPath F P, Q.a < bstar ∧ bstar < Q.b := by
  classical
  let Hi : Finset ℕ := (Finset.range L.length).filter
    (fun i => ∃ j, ∃ _ : j < P.length, bstar < j ∧ L[i]? = some P[j])
  have hHi_ne : Hi.Nonempty := ⟨L.length - 1, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.sub_lt (List.length_pos_of_ne_nil hL_ne) Nat.one_pos),
     P.length - 1, by omega, by omega,
     List.getElem?_eq_some_iff.mpr ⟨Nat.sub_lt (List.length_pos_of_ne_nil hL_ne) Nat.one_pos, hLE⟩⟩⟩
  obtain ⟨m₂, hm₂_in, hm₂_min⟩ : ∃ m₂ ∈ Hi, ∀ x ∈ Hi, m₂ ≤ x :=
    ⟨Hi.min' hHi_ne, Finset.min'_mem Hi hHi_ne, fun x hx => Finset.min'_le Hi x hx⟩
  have hm₂_mem := Finset.mem_filter.mp hm₂_in
  have hm₂_lt : m₂ < L.length := Finset.mem_range.mp hm₂_mem.1
  obtain ⟨b, hb_lt, hb_gt, hb_eq⟩ := hm₂_mem.2
  have hm₂_pos : 0 < m₂ := by
    by_contra h0
    have hm₂0 : m₂ = 0 := by omega
    rw [hm₂0, List.getElem?_eq_some_iff] at hb_eq
    rcases hb_eq with ⟨_, h0eq⟩
    rw [hL0] at h0eq
    have heq := (hP.2.1.getElem_inj_iff).mp h0eq
    omega
  let Lo : Finset ℕ := (Finset.range m₂).filter
    (fun i => ∃ j, ∃ _ : j < P.length, j < bstar ∧ L[i]? = some P[j])
  have hLo_ne : Lo.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hm₂_pos, 0, by omega, hb_lo,
     List.getElem?_eq_some_iff.mpr ⟨List.length_pos_of_ne_nil hL_ne, hL0⟩⟩⟩
  obtain ⟨m₁, hm₁_in, hm₁_max⟩ : ∃ m₁ ∈ Lo, ∀ x ∈ Lo, x ≤ m₁ :=
    ⟨Lo.max' hLo_ne, Finset.max'_mem Lo hLo_ne, fun x hx => Finset.le_max' Lo x hx⟩
  have hm₁_mem := Finset.mem_filter.mp hm₁_in
  have hm₁_lt : m₁ < m₂ := Finset.mem_range.mp hm₁_mem.1
  obtain ⟨a, ha_lt, ha_lt_b, ha_eq⟩ := hm₁_mem.2
  have hseg_len : (pathSegOpen L m₁ (m₂ + 1)).length = m₂ - m₁ + 1 := by
    rw [pathSegOpen_length L (by omega) (by omega)]; omega
  have hseg0 : (pathSegOpen L m₁ (m₂ + 1))[0]'(by omega) = P[a] := by
    rw [pathSegOpen_getElem L (by omega)]
    rcases List.getElem?_eq_some_iff.mp ha_eq with ⟨_, h1eq⟩
    simpa using h1eq
  have hsegb : (pathSegOpen L m₁ (m₂ + 1))[(pathSegOpen L m₁ (m₂ + 1)).length - 1]'(by omega) = P[b] := by
    have hidx : (pathSegOpen L m₁ (m₂ + 1)).length - 1 < (pathSegOpen L m₁ (m₂ + 1)).length := by omega
    rw [pathSegOpen_getElem L hidx]
    rcases List.getElem?_eq_some_iff.mp hb_eq with ⟨hlt2, h2eq⟩
    have hm12 : m₁ + ((pathSegOpen L m₁ (m₂ + 1)).length - 1) = m₂ := by omega
    have hpeq : L[m₁ + ((pathSegOpen L m₁ (m₂ + 1)).length - 1)]'(by omega) = L[m₂]'hlt2 := by congr 1
    exact hpeq.trans h2eq
  have hseg_int : ∀ i (hi : i < (pathSegOpen L m₁ (m₂ + 1)).length),
      0 < i → i + 1 < (pathSegOpen L m₁ (m₂ + 1)).length → (pathSegOpen L m₁ (m₂ + 1))[i] ∉ P := by
    intro i hi hi0 hi1 hmem
    rw [List.mem_iff_getElem] at hmem
    rcases hmem with ⟨j, hj, hj_eq⟩
    rw [pathSegOpen_getElem L hi] at hj_eq
    have hmid_lt : m₁ + i < m₂ := by omega
    have hmid_gt : m₁ < m₁ + i := by omega
    rcases lt_trichotomy j bstar with hj_lo | rfl | hj_hi
    · have hle := hm₁_max (m₁ + i) (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hmid_lt, j, hj, hj_lo,
         List.getElem?_eq_some_iff.mpr ⟨by omega, hj_eq.symm⟩⟩)
      omega
    · exact hL_out (hj_eq.symm ▸ List.getElem_mem (by omega))
    · have hle := hm₂_min (m₁ + i) (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), j, hj, hj_hi,
         List.getElem?_eq_some_iff.mpr ⟨by omega, hj_eq.symm⟩⟩)
      omega
  obtain ⟨Q, hQa, hQb⟩ := ppath_of_simple_list (a := a) (b := b) (by omega) hb_lt
    (by omega) (pathSegOpen_nodup hL_nd m₁ (m₂ + 1)) (pathSegOpen_isChain hL_ch m₁ (m₂ + 1))
    hseg0 hsegb hseg_int
  exact ⟨Q, by rw [hQa]; exact ha_lt_b, by rw [hQb]; exact hb_gt⟩

/-- A vine relative to `(r, ℓ)`: nonempty list of `P`-paths with `a₀ < r`, `ℓ < b_{last}`, and
`a_{i+1} < b_i`. -/
def IsVine {W : Type*} {F : SimpleGraph W} {P : List W} (r ℓ : ℕ) (vs : List (PPath F P)) : Prop :=
  1 ≤ vs.length ∧
  (∀ h : vs ≠ [], (vs.head h).a < r) ∧
  (∀ h : vs ≠ [], ℓ < (vs.getLast h).b) ∧
  ∀ i (hi : i + 1 < vs.length), vs[i + 1].a < vs[i].b

/-- Step 1 of Case A (`PROOF_R1.md` §2.5): existence of a vine whenever `1 ≤ r ≤ ℓ < P.length - 2`. -/
theorem exists_vine {W : Type*} [Fintype W] {F : SimpleGraph W} (h2 : IsTwoConnected F)
    {P : List W} (hP : IsPathList F P) {r ℓ : ℕ}
    (hr1 : 1 ≤ r) (hrℓ : r ≤ ℓ) (hℓ_hi : ℓ + 2 < P.length) :
    ∃ vs : List (PPath F P), IsVine r ℓ vs := by
  classical
  let ReachablePrefix (b : ℕ) : Prop :=
    ∃ vs : List (PPath F P), vs ≠ [] ∧
      (∀ h : vs ≠ [], (vs.head h).a < r) ∧
      (∀ i (hi : i + 1 < vs.length), vs[i + 1].a < vs[i].b) ∧
      (∀ h : vs ≠ [], (vs.getLast h).b = b)
  let Good (b : ℕ) : Prop := b = r ∨ ReachablePrefix b
  have hGr : Good r := Or.inl rfl
  let bstar := Nat.findGreatest Good (P.length - 1)
  have hbstar_le : bstar ≤ P.length - 1 := Nat.findGreatest_le _
  have hbstar_good : Good bstar :=
    Nat.findGreatest_spec (P := Good) (m := r) (by omega) hGr
  have hr_le_bstar : r ≤ bstar := Nat.le_findGreatest (by omega) hGr
  by_cases hgt : ℓ < bstar
  · rcases hbstar_good with hEq | ⟨vs, hne, hhd, hstep, hlast⟩
    · omega
    · refine ⟨vs, List.length_pos_of_ne_nil hne, hhd, fun h => ?_, hstep⟩
      rw [hlast h]; exact hgt
  · have hb_le_ℓ : bstar ≤ ℓ := Nat.le_of_not_lt hgt
    have hb_lo : 1 ≤ bstar := by omega
    have hb_hi : bstar + 2 < P.length := by omega
    let S : Set W := {x : W | x ≠ P[bstar]}
    have hne0 : P[0] ≠ P[bstar] := fun h => by have := (hP.2.1.getElem_inj_iff).mp h; omega
    have hneE : P[P.length - 1] ≠ P[bstar] := fun h => by have := (hP.2.1.getElem_inj_iff).mp h; omega
    obtain ⟨w⟩ := h2.2.2 P[bstar] ⟨P[0], hne0⟩ ⟨P[P.length - 1], hneE⟩
    let f : F.induce S ↪g F := SimpleGraph.Embedding.induce S
    let q := w.bypass.map f.toHom
    have hL_nd : q.support.Nodup := (w.bypass_isPath.map f.injective).support_nodup
    have hL_ch : q.support.IsChain F.Adj := walk_support_isChain q
    have hL_ne : q.support ≠ [] := SimpleGraph.Walk.support_ne_nil q
    have hL0 : q.support[0]'(List.length_pos_of_ne_nil hL_ne) = P[0] := by
      rw [← List.head_eq_getElem_zero hL_ne]; exact SimpleGraph.Walk.head_support q
    have hLE : q.support[q.support.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hL_ne) Nat.one_pos) =
        P[P.length - 1] := by
      rw [← List.getLast_eq_getElem hL_ne]; exact SimpleGraph.Walk.getLast_support q
    have hL_out : P[bstar] ∉ q.support := by
      intro hmem
      dsimp only [q] at hmem
      rw [SimpleGraph.Walk.support_map] at hmem
      rcases List.mem_map.mp hmem with ⟨⟨z, hz⟩, _, hzeq⟩
      exact hz (by simpa [f] using hzeq)
    obtain ⟨Q, hQa, hQb⟩ := extract_ppath_of_avoiding_path hP hb_lo hb_hi hL_nd hL_ch hL_ne hL0 hLE hL_out
    have hQb_lt : Q.b < P.length := Q.hb_lt
    have hQb_good : Good Q.b := by
      right
      rcases hbstar_good with hEq | ⟨vs, hne, hhd, hstep, hlast⟩
      · refine ⟨[Q], List.cons_ne_nil _ _, fun _ => by simp; omega,
          fun i hi => by simp at hi, fun _ => by simp⟩
      · refine ⟨vs ++ [Q], List.append_ne_nil_of_right_ne_nil vs (List.cons_ne_nil _ _),
          fun h => by simpa [List.head_append_of_ne_nil hne] using hhd hne, ?_,
          fun h => by simp⟩
        intro i hi
        rw [List.length_append, List.length_singleton] at hi
        by_cases hil : i + 1 < vs.length
        · have := hstep i hil
          rwa [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
        · have hi_eq : i + 1 = vs.length := by omega
          have hright : (vs ++ [Q])[i + 1]'(by simp; omega) = Q := by
            rw [List.getElem_append_right (by omega)]
            simp [show i + 1 - vs.length = 0 by omega]
          have hleft : (vs ++ [Q])[i]'(by simp; omega) = vs[i]'(by omega) :=
            List.getElem_append_left (by omega)
          rw [hright, hleft]
          have hvl := hlast hne
          rw [List.getLast_eq_getElem hne] at hvl
          have hveq : vs[i]'(by omega) = vs[vs.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos) := by
            congr 1; omega
          rw [hveq, hvl]
          exact hQa
    have := Nat.le_findGreatest (P := Good) (n := P.length - 1) (m := Q.b) (by omega) hQb_good
    change Q.b ≤ bstar at this
    omega

end

end KGLow
