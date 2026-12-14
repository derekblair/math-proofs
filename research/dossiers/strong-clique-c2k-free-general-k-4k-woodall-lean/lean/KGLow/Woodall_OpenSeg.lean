module

public import KGLow.Woodall_Path
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
  #4a `KGLow.Woodall_OpenSeg`: 2-connectivity, half-open walk segments (`IsOpenWalk`,
  `pathSegOpen`, `pathSegOpenRev`), and Sublemma W4.0 (`exists_fan_path` and right variant).
-/

namespace KGLow

open SimpleGraph

@[expose] public section

/-- A finite simple graph `F` on `W` is 2-connected if `|W| ≥ 3`, `F` is connected, and every
single-vertex deletion `F - v` is preconnected. -/
def IsTwoConnected {W : Type*} [Fintype W] (F : SimpleGraph W) : Prop :=
  3 ≤ Fintype.card W ∧ F.Connected ∧ ∀ v : W, (F.induce {x : W | x ≠ v}).Preconnected

/-- Half-open walk list from `u` to `v` (containing `u` when nonempty, excluding `v`). -/
def IsOpenWalk {W : Type*} (F : SimpleGraph W) (u v : W) (L : List W) : Prop :=
  L.IsChain F.Adj ∧ ((L = [] ∧ u = v) ∨ ∃ h : L ≠ [], L.head h = u ∧ F.Adj (L.getLast h) v)

lemma isOpenWalk_nil {W : Type*} (F : SimpleGraph W) (u : W) : IsOpenWalk F u u [] :=
  ⟨List.IsChain.nil, Or.inl ⟨rfl, rfl⟩⟩

lemma isOpenWalk_single {W : Type*} {F : SimpleGraph W} {u v : W} (h : F.Adj u v) :
    IsOpenWalk F u v [u] :=
  ⟨List.isChain_singleton _, Or.inr ⟨List.cons_ne_nil _ _, rfl, h⟩⟩

lemma isOpenWalk_append {W : Type*} {F : SimpleGraph W} {u v w : W} {L₁ L₂ : List W}
    (h₁ : IsOpenWalk F u v L₁) (h₂ : IsOpenWalk F v w L₂) :
    IsOpenWalk F u w (L₁ ++ L₂) := by
  rcases h₁ with ⟨hc₁, ⟨rfl, rfl⟩ | ⟨hn₁, hh₁, hl₁⟩⟩
  · simpa using h₂
  · rcases h₂ with ⟨hc₂, ⟨rfl, rfl⟩ | ⟨hn₂, hh₂, hl₂⟩⟩
    · simpa using ⟨hc₁, Or.inr ⟨hn₁, hh₁, hl₁⟩⟩
    · refine ⟨hc₁.append hc₂ fun x hx y hy => ?_, Or.inr ?_⟩
      · rw [List.getLast?_eq_some_getLast hn₁, Option.mem_some_iff] at hx
        rw [List.head?_eq_some_head hn₂, Option.mem_some_iff] at hy
        subst hx; subst hy; rwa [hh₂]
      · refine ⟨List.append_ne_nil_of_left_ne_nil hn₁ L₂, ?_, ?_⟩
        · simpa [List.head_append_of_ne_nil hn₁] using hh₁
        · simpa [List.getLast_append_right hn₂] using hl₂

lemma isCycleList_of_isOpenWalk_self {W : Type*} {F : SimpleGraph W} {u : W} {L : List W}
    (hw : IsOpenWalk F u u L) (hnd : L.Nodup) (hlen : 3 ≤ L.length) :
    IsCycleList F L := by
  have hne : L ≠ [] := List.ne_nil_of_length_pos (by omega)
  rcases hw with ⟨hc, ⟨rfl, _⟩ | ⟨_, hh, hl⟩⟩
  · exact absurd rfl hne
  · exact ⟨hlen, hnd, hc, fun h => by rwa [hh]⟩

/-- Half-open forward slice `P[u .. w-1]` of a vertex list `P`. -/
def pathSegOpen {W : Type*} (P : List W) (u w : ℕ) : List W :=
  (P.drop u).take (w - u)

lemma pathSegOpen_length {W : Type*} (P : List W) {u w : ℕ} (huw : u ≤ w) (hw : w ≤ P.length) :
    (pathSegOpen P u w).length = w - u := by
  simp only [pathSegOpen, List.length_take, List.length_drop]
  omega

lemma pathSegOpen_nodup {W : Type*} {P : List W} (hnd : P.Nodup) (u w : ℕ) :
    (pathSegOpen P u w).Nodup :=
  ((List.take_sublist _ _).trans (List.drop_sublist _ _)).nodup hnd

lemma pathSegOpen_isChain {W : Type*} {F : SimpleGraph W} {P : List W}
    (hc : P.IsChain F.Adj) (u w : ℕ) : (pathSegOpen P u w).IsChain F.Adj :=
  (hc.drop u).take (w - u)

lemma pathSegOpen_getElem {W : Type*} (P : List W) {u w i : ℕ}
    (hi : i < (pathSegOpen P u w).length) :
    (pathSegOpen P u w)[i] = P[u + i]'(by
      simp only [pathSegOpen, List.length_take, List.length_drop] at hi; omega) := by
  simp only [pathSegOpen, List.getElem_take, List.getElem_drop]

lemma mem_pathSegOpen_iff {W : Type*} (P : List W) {u w : ℕ} (huw : u ≤ w) (hw : w ≤ P.length)
    (x : W) : x ∈ pathSegOpen P u w ↔ ∃ j, ∃ _ : j < P.length, u ≤ j ∧ j < w ∧ x = P[j] := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, hix⟩
    have hlt := hi
    rw [pathSegOpen_length P huw hw] at hlt
    exact ⟨u + i, by omega, by omega, by omega, hix.symm.trans (pathSegOpen_getElem P hi)⟩
  · rintro ⟨j, hj, hj1, hj2, hxj⟩
    have hlen : j - u < (pathSegOpen P u w).length := by
      rw [pathSegOpen_length P huw hw]; omega
    refine ⟨j - u, hlen, ?_⟩
    rw [pathSegOpen_getElem P hlen, hxj]
    congr 1; omega

lemma pathSegOpen_isOpenWalk {W : Type*} {F : SimpleGraph W} {P : List W}
    (hP : IsPathList F P) {u w : ℕ} (huw : u ≤ w) (hw : w < P.length) :
    IsOpenWalk F (P[u]'(by omega)) P[w] (pathSegOpen P u w) := by
  refine ⟨pathSegOpen_isChain hP.2.2 u w, ?_⟩
  by_cases hEq : u = w
  · subst hEq; simp [pathSegOpen]
  · have hlen : (pathSegOpen P u w).length = w - u := pathSegOpen_length P huw (by omega)
    have hpos : 0 < (pathSegOpen P u w).length := by omega
    have hne : pathSegOpen P u w ≠ [] := List.ne_nil_of_length_pos hpos
    refine Or.inr ⟨hne, ?_, ?_⟩
    · rw [List.head_eq_getElem_zero, pathSegOpen_getElem P hpos]; simp
    · rw [List.getLast_eq_getElem hne, pathSegOpen_getElem P (by omega)]
      have hidx : u + ((pathSegOpen P u w).length - 1) = w - 1 := by omega
      have hweq : w - 1 + 1 = w := by omega
      have hadj : F.Adj P[w - 1] P[w - 1 + 1] :=
        List.isChain_iff_getElem.mp hP.2.2 (w - 1) (by omega)
      simpa [hidx, hweq] using hadj

/-- Half-open reversed slice `P[w .. u+1]` from `P[w]` toward `P[u]` (excluding `P[u]`). -/
def pathSegOpenRev {W : Type*} (P : List W) (u w : ℕ) : List W :=
  (pathSegOpen P (u + 1) (w + 1)).reverse

lemma pathSegOpenRev_length {W : Type*} (P : List W) {u w : ℕ} (huw : u ≤ w) (hw : w < P.length) :
    (pathSegOpenRev P u w).length = w - u := by
  dsimp only [pathSegOpenRev]
  rw [List.length_reverse, pathSegOpen_length P (by omega) (by omega)]
  omega

lemma pathSegOpenRev_nodup {W : Type*} {P : List W} (hnd : P.Nodup) (u w : ℕ) :
    (pathSegOpenRev P u w).Nodup :=
  List.nodup_reverse.mpr (pathSegOpen_nodup hnd (u + 1) (w + 1))

lemma pathSegOpenRev_isChain {W : Type*} {F : SimpleGraph W} {P : List W}
    (hc : P.IsChain F.Adj) (u w : ℕ) : (pathSegOpenRev P u w).IsChain F.Adj :=
  isChain_reverse_symm F (pathSegOpen_isChain hc (u + 1) (w + 1))

lemma mem_pathSegOpenRev_iff {W : Type*} (P : List W) {u w : ℕ} (huw : u ≤ w) (hw : w < P.length)
    (x : W) : x ∈ pathSegOpenRev P u w ↔ ∃ j, ∃ _ : j < P.length, u < j ∧ j ≤ w ∧ x = P[j] := by
  dsimp only [pathSegOpenRev]
  rw [List.mem_reverse, mem_pathSegOpen_iff P (by omega) (by omega)]
  constructor
  · rintro ⟨j, hj, hj1, hj2, hxj⟩; exact ⟨j, hj, by omega, by omega, hxj⟩
  · rintro ⟨j, hj, hj1, hj2, hxj⟩; exact ⟨j, hj, by omega, by omega, hxj⟩

lemma pathSegOpenRev_ends {W : Type*} (P : List W)
    {u w : ℕ} (huw : u < w) (hw : w < P.length) :
    ∃ hne : pathSegOpenRev P u w ≠ [],
      (pathSegOpenRev P u w).head hne = P[w] ∧
      (pathSegOpenRev P u w).getLast hne = P[u + 1]'(by omega) := by
  have hlen0 : (pathSegOpen P (u + 1) (w + 1)).length = w - u := by
    rw [pathSegOpen_length P (by omega) (by omega)]; omega
  have hne0 : pathSegOpen P (u + 1) (w + 1) ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hne : pathSegOpenRev P u w ≠ [] := List.reverse_ne_nil_iff.mpr hne0
  refine ⟨hne, ?_, ?_⟩
  · dsimp only [pathSegOpenRev]
    rw [List.head_reverse hne, List.getLast_eq_getElem hne0]
    rw [pathSegOpen_getElem P (by omega)]
    congr 1; omega
  · dsimp only [pathSegOpenRev]
    rw [List.getLast_reverse hne, List.head_eq_getElem_zero]
    exact pathSegOpen_getElem P (by omega)

lemma pathSegOpenRev_isOpenWalk {W : Type*} {F : SimpleGraph W} {P : List W}
    (hP : IsPathList F P) {u w : ℕ} (huw : u ≤ w) (hw : w < P.length) :
    IsOpenWalk F P[w] (P[u]'(by omega)) (pathSegOpenRev P u w) := by
  refine ⟨pathSegOpenRev_isChain hP.2.2 u w, ?_⟩
  by_cases hEq : u = w
  · subst hEq; simp [pathSegOpenRev, pathSegOpen]
  · obtain ⟨hne, hh, hl⟩ := pathSegOpenRev_ends P (u := u) (w := w) (by omega) hw
    refine Or.inr ⟨hne, hh, ?_⟩
    rw [hl]
    exact (List.isChain_iff_getElem.mp hP.2.2 u (by omega)).symm

lemma pathSegOpen_reverse_eq_pathSegOpenRev {W : Type*} (P : List W) {u w : ℕ} (huw : u ≤ w)
    (hw : w < P.length) :
    (pathSegOpen P u (w + 1)).reverse.dropLast = pathSegOpenRev P u w := by
  have htake : pathSegOpen P u (w + 1) = P[u] :: pathSegOpen P (u + 1) (w + 1) := by
    simp only [pathSegOpen]
    have hsub : w + 1 - u = (w - u) + 1 := by omega
    rw [hsub]
    have hdrop : P.drop u = P[u] :: P.drop (u + 1) := List.drop_eq_getElem_cons (by omega)
    rw [hdrop, List.take_succ_cons]
    have : w - u = w + 1 - (u + 1) := by omega
    rw [this]
  rw [htake, List.reverse_cons, List.dropLast_concat, pathSegOpenRev]

/-- **Sublemma W4.0 (Fan-Path Sublemma):** on prefix `P[0..r]` where `r ∈ S ⊆ {1..r}` and every
`i ∈ S` is adjacent to `P[0]`, for any `a < r` there is a half-open simple walk from `P[a]` to
`P[r]` inside `{P[j] : j < r}` of length `≥ S.card`. -/
lemma exists_fan_path {W : Type*} {F : SimpleGraph W} {P : List W} (hP : IsPathList F P)
    {r a : ℕ} (hr : r < P.length) (har : a < r) {S : Finset ℕ}
    (hS_sub : ∀ i ∈ S, 1 ≤ i ∧ i ≤ r) (hrS : r ∈ S)
    (hS_adj : ∀ i (hi : i ∈ S), F.Adj (P[0]'(by omega)) (P[i]'(by have := (hS_sub i hi).2; omega))) :
    ∃ L : List W, IsOpenWalk F (P[a]'(by omega)) P[r] L ∧ L.Nodup ∧
      (∀ z ∈ L, ∃ j, ∃ _ : j < P.length, j < r ∧ z = P[j]) ∧ S.card ≤ L.length := by
  by_cases ha0 : a = 0
  · subst ha0
    refine ⟨pathSegOpen P 0 r, pathSegOpen_isOpenWalk hP (Nat.zero_le r) hr,
      pathSegOpen_nodup hP.2.1 0 r, ?_, ?_⟩
    · intro z hz
      rw [mem_pathSegOpen_iff P (Nat.zero_le r) (by omega)] at hz
      rcases hz with ⟨j, hj, _, hjr, hzj⟩; exact ⟨j, hj, hjr, hzj⟩
    · rw [pathSegOpen_length P (Nat.zero_le r) (by omega)]
      have hsub : S ⊆ Finset.Ico 1 (r + 1) := fun i hi => by
        have := hS_sub i hi; exact Finset.mem_Ico.mpr ⟨this.1, by omega⟩
      have hcard := Finset.card_le_card hsub
      rw [Nat.card_Ico] at hcard; omega
  · have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
    let T : Finset ℕ := S.filter (fun i => a < i)
    have hrT : r ∈ T := Finset.mem_filter.mpr ⟨hrS, har⟩
    let x : ℕ := T.min' ⟨r, hrT⟩
    have hxT : x ∈ T := Finset.min'_mem T ⟨r, hrT⟩
    have hxS : x ∈ S := (Finset.mem_filter.mp hxT).1
    have hax : a < x := (Finset.mem_filter.mp hxT).2
    have hxr : x ≤ r := (hS_sub x hxS).2
    have hadj0x : F.Adj (P[0]'(by omega)) (P[x]'(by omega)) := hS_adj x hxS
    let L₁ := pathSegOpenRev P 0 a
    let L₂ : List W := [P[0]'(by omega)]
    let L₃ := pathSegOpen P x r
    refine ⟨L₁ ++ L₂ ++ L₃, ?_, ?_, ?_, ?_⟩
    · have hw1 : IsOpenWalk F (P[a]'(by omega)) (P[0]'(by omega)) L₁ :=
        pathSegOpenRev_isOpenWalk hP (Nat.zero_le a) (by omega)
      have hw2 : IsOpenWalk F (P[0]'(by omega)) (P[x]'(by omega)) L₂ := isOpenWalk_single hadj0x
      have hw3 : IsOpenWalk F (P[x]'(by omega)) P[r] L₃ := pathSegOpen_isOpenWalk hP hxr hr
      exact isOpenWalk_append (isOpenWalk_append hw1 hw2) hw3
    · have h12 : (L₁ ++ L₂).Nodup := by
        rw [List.nodup_append]
        refine ⟨pathSegOpenRev_nodup hP.2.1 0 a, List.nodup_singleton _, fun z₁ hz1 z₂ hz2 hEq => ?_⟩
        rw [List.mem_singleton] at hz2; rw [hEq, hz2] at hz1
        rw [mem_pathSegOpenRev_iff P (Nat.zero_le a) (by omega)] at hz1
        rcases hz1 with ⟨j, _, hj0, _, heq⟩
        have := (hP.2.1.getElem_inj_iff).mp heq; omega
      rw [List.nodup_append]
      refine ⟨h12, pathSegOpen_nodup hP.2.1 x r, fun z₁ hz12 z₂ hz3 hEq => ?_⟩
      rw [mem_pathSegOpen_iff P hxr (by omega)] at hz3
      rcases hz3 with ⟨j, _, hjx, _, hzj⟩
      rw [hEq, hzj] at hz12
      rcases List.mem_append.mp hz12 with hz1 | hz2
      · rw [mem_pathSegOpenRev_iff P (Nat.zero_le a) (by omega)] at hz1
        rcases hz1 with ⟨k, _, _, hka, heq⟩
        have := (hP.2.1.getElem_inj_iff).mp heq; omega
      · rw [List.mem_singleton] at hz2
        have := (hP.2.1.getElem_inj_iff).mp hz2; omega
    · intro z hz
      rcases List.mem_append.mp hz with hz12 | hz3
      · rcases List.mem_append.mp hz12 with hz1 | hz2
        · rw [mem_pathSegOpenRev_iff P (Nat.zero_le a) (by omega)] at hz1
          rcases hz1 with ⟨j, hj, _, hja, hzj⟩; exact ⟨j, hj, by omega, hzj⟩
        · rw [List.mem_singleton] at hz2; exact ⟨0, by omega, by omega, hz2⟩
      · rw [mem_pathSegOpen_iff P hxr (by omega)] at hz3
        rcases hz3 with ⟨j, hj, _, hjr, hzj⟩; exact ⟨j, hj, hjr, hzj⟩
    · have hlen : (L₁ ++ L₂ ++ L₃).length = a + 1 + (r - x) := by
        simp only [List.length_append, L₁, L₂, L₃,
          pathSegOpenRev_length P (Nat.zero_le a) (by omega),
          List.length_singleton, pathSegOpen_length P hxr (by omega)]
        omega
      have hsub : S.erase r ⊆ Finset.Ico 1 (a + 1) ∪ Finset.Ico x r := by
        intro i hi
        rw [Finset.mem_erase] at hi
        have hiS := hS_sub i hi.2
        by_cases hia : i ≤ a
        · exact Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨hiS.1, by omega⟩)
        · have hxi : x ≤ i := Finset.min'_le T i (Finset.mem_filter.mpr ⟨hi.2, by omega⟩)
          exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨hxi, by omega⟩)
      have hcard := Finset.card_le_card hsub
      have hcard_u : (Finset.Ico 1 (a + 1) ∪ Finset.Ico x r).card ≤ a + (r - x) := by
        refine (Finset.card_union_le _ _).trans ?_
        rw [Nat.card_Ico, Nat.card_Ico]; omega
      rw [Finset.card_erase_of_mem hrS] at hcard
      omega

/-- **Right-endpoint variant of Sublemma W4.0:** on suffix `P[ℓ..p-1]` where `ℓ ∈ S₂ ⊆ {ℓ..p-2}`
and every `j ∈ S₂` is adjacent to `P[p-1]`, for `ℓ < b_t ≤ p - 1` there is a half-open simple walk
from `P[b_t]` to `P[ℓ]` inside `{P[j] : ℓ < j}` of length `≥ S₂.card`. -/
lemma exists_fan_path_right {W : Type*} {F : SimpleGraph W} {P : List W} (hP : IsPathList F P)
    {ℓ bt : ℕ} (hℓ : ℓ < bt) (hbt : bt < P.length) {S₂ : Finset ℕ}
    (hS₂_sub : ∀ j ∈ S₂, ℓ ≤ j ∧ j + 1 < P.length) (hℓS₂ : ℓ ∈ S₂)
    (hS₂_adj : ∀ j (hj : j ∈ S₂), F.Adj (P[P.length - 1]'(by omega)) (P[j]'(by have := (hS₂_sub j hj).2; omega))) :
    ∃ L : List W, IsOpenWalk F P[bt] (P[ℓ]'(by omega)) L ∧ L.Nodup ∧
      (∀ z ∈ L, ∃ j, ∃ _ : j < P.length, ℓ < j ∧ z = P[j]) ∧ S₂.card ≤ L.length := by
  let Prev := (pathSegOpen P ℓ P.length).reverse
  have hlen_p : (pathSegOpen P ℓ P.length).length = P.length - ℓ :=
    pathSegOpen_length P (by omega) le_rfl
  have hPrev_len : Prev.length = P.length - ℓ := by
    simp only [Prev, List.length_reverse, hlen_p]
  have hPrev_path : IsPathList F Prev :=
    ⟨by omega, List.nodup_reverse.mpr (pathSegOpen_nodup hP.2.1 ℓ P.length),
      isChain_reverse_symm F (pathSegOpen_isChain hP.2.2 ℓ P.length)⟩
  have hPrev_get : ∀ i (hi : i < Prev.length),
      Prev[i] = P[P.length - 1 - i]'(by omega) := by
    intro i hi
    simp only [Prev, List.getElem_reverse]
    have hlt : (pathSegOpen P ℓ P.length).length - 1 - i < (pathSegOpen P ℓ P.length).length := by
      omega
    rw [pathSegOpen_getElem P hlt]
    congr 1; omega
  let r' := P.length - 1 - ℓ
  let a' := P.length - 1 - bt
  let S' := S₂.image (fun j => P.length - 1 - j)
  have hS'_sub : ∀ i ∈ S', 1 ≤ i ∧ i ≤ r' := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
    have := hS₂_sub j hj; omega
  have hr'S' : r' ∈ S' := Finset.mem_image.mpr ⟨ℓ, hℓS₂, rfl⟩
  have hS'_adj : ∀ i (hi : i ∈ S'),
      F.Adj (Prev[0]'(by omega)) (Prev[i]'(by have := (hS'_sub i hi).2; omega)) := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
    have hj_b := hS₂_sub j hj
    rw [hPrev_get 0 (by omega), hPrev_get (P.length - 1 - j) (by omega)]
    have hidx1 : P.length - 1 - 0 = P.length - 1 := by omega
    have hidx2 : P.length - 1 - (P.length - 1 - j) = j := by omega
    simpa [hidx1, hidx2] using hS₂_adj j hj
  obtain ⟨L, hw, hnd, hmem, hcard⟩ :=
    exists_fan_path hPrev_path (r := r') (a := a') (by omega) (by omega) hS'_sub hr'S' hS'_adj
  have hS'_card : S'.card = S₂.card :=
    Finset.card_image_of_injOn fun x hx y hy hxy => by
      have hx' := hS₂_sub x hx; have hy' := hS₂_sub y hy; omega
  rw [hPrev_get a' (by omega), hPrev_get r' (by omega)] at hw
  have hbt_idx : P.length - 1 - a' = bt := by omega
  have hℓ_idx : P.length - 1 - r' = ℓ := by omega
  refine ⟨L, by simpa [hbt_idx, hℓ_idx] using hw, hnd, ?_, by omega⟩
  intro z hz
  rcases hmem z hz with ⟨i, hi, hir', hzi⟩
  rw [hPrev_get i hi] at hzi
  exact ⟨P.length - 1 - i, by omega, by omega, hzi⟩

end

end KGLow
