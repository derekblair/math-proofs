module

public import KGLow.Woodall_VineExist

/-!
  #4d `KGLow.Woodall_VineMin`: Minimality of vine length and properties (i)–(iv)
  (no skipping, boundary tightness, strict monotonicity, pairwise internal disjointness;
  `PROOF_R1.md` §2.5, Case A Step 2).
-/

namespace KGLow

open SimpleGraph

@[expose] public section

private lemma isVine_eraseIdx_mid {W : Type*} {F : SimpleGraph W} {P : List W} {r ℓ : ℕ}
    {vs : List (PPath F P)} (hV : IsVine r ℓ vs) {p : ℕ}
    (hp1 : 1 ≤ p) (hp2 : p + 1 < vs.length)
    (hskip : vs[p + 1].a < vs[p - 1].b) :
    IsVine r ℓ (vs.eraseIdx p) := by
  have hlen' : (vs.eraseIdx p).length = vs.length - 1 := List.length_eraseIdx_of_lt (by omega)
  have hne : vs ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hne' : vs.eraseIdx p ≠ [] := List.ne_nil_of_length_pos (by omega)
  refine ⟨by omega, fun h => ?_, fun h => ?_, fun j hj => ?_⟩
  · have h0 : (vs.eraseIdx p)[0]'(by omega) = vs[0]'(by omega) :=
      List.getElem_eraseIdx_of_lt (by omega) (by omega)
    rw [List.head_eq_getElem_zero, h0]
    simpa [List.head_eq_getElem_zero] using hV.2.1 hne
  · rw [List.getLast_eq_getElem h]
    have hidx1 : (vs.eraseIdx p).length - 1 < (vs.eraseIdx p).length := by omega
    have hge : p ≤ (vs.eraseIdx p).length - 1 := by omega
    rw [List.getElem_eraseIdx_of_ge hidx1 hge]
    have hidx2 : (vs.eraseIdx p).length - 1 + 1 = vs.length - 1 := by omega
    have hpeq : vs[(vs.eraseIdx p).length - 1 + 1]'(by omega) = vs[vs.length - 1]'(by omega) := by
      congr 1
    rw [hpeq]
    simpa [List.getLast_eq_getElem hne] using hV.2.2.1 hne
  · by_cases hjp : j + 1 < p
    · rw [List.getElem_eraseIdx_of_lt hj hjp, List.getElem_eraseIdx_of_lt (by omega) (by omega)]
      exact hV.2.2.2 j (by omega)
    · by_cases hje : j + 1 = p
      · have hj_eq : j = p - 1 := by omega
        rw [List.getElem_eraseIdx_of_ge hj (by omega),
            List.getElem_eraseIdx_of_lt (by omega) (by omega)]
        have hp1_eq : vs[j + 1 + 1]'(by omega) = vs[p + 1]'hp2 := by congr 1; omega
        have hp2_eq : vs[j]'(by omega) = vs[p - 1]'(by omega) := by congr 1
        rw [hp1_eq, hp2_eq]
        exact hskip
      · rw [List.getElem_eraseIdx_of_ge hj (by omega),
            List.getElem_eraseIdx_of_ge (by omega) (by omega)]
        have hidx3 : vs[j + 1 + 1]'(by omega) = vs[(j + 1) + 1]'(by omega) := by congr 1
        exact hV.2.2.2 (j + 1) (by omega)

private lemma getElem_take_append_drop {α : Type*} (vs : List α) {i j : ℕ}
    (hij : i < j) (hj : j < vs.length) (x : α) :
    (vs.take i ++ [x] ++ vs.drop (j + 1)).length = vs.length - (j - i) ∧
      (∀ k (hk : k < i),
        (vs.take i ++ [x] ++ vs.drop (j + 1))[k]'(by rw [List.length_append, List.length_append, List.length_take_of_le (by omega), List.length_singleton, List.length_drop]; omega) = vs[k]'(by omega)) ∧
      (vs.take i ++ [x] ++ vs.drop (j + 1))[i]'(by rw [List.length_append, List.length_append, List.length_take_of_le (by omega), List.length_singleton, List.length_drop]; omega) = x ∧
      (∀ k (hk1 : i < k) (hk2 : k < vs.length - (j - i)),
        (vs.take i ++ [x] ++ vs.drop (j + 1))[k]'(by rw [List.length_append, List.length_append, List.length_take_of_le (by omega), List.length_singleton, List.length_drop]; omega) = vs[k + (j - i)]'(by omega)) := by
  have hlen_take : (vs.take i).length = i := List.length_take_of_le (by omega)
  have hlen_drop : (vs.drop (j + 1)).length = vs.length - (j + 1) := List.length_drop
  have hlen : (vs.take i ++ [x] ++ vs.drop (j + 1)).length = vs.length - (j - i) := by
    simp only [List.length_append, List.length_singleton, hlen_take, hlen_drop]; omega
  refine ⟨hlen, ?_, ?_, ?_⟩
  · intro k hk
    simp only [List.append_assoc]
    rw [List.getElem_append_left (by rw [hlen_take]; omega), List.getElem_take]
  · simp only [List.append_assoc]
    rw [List.getElem_append_right (by rw [hlen_take])]
    have hsub : i - (vs.take i).length = 0 := by omega
    have hpeq : (x :: vs.drop (j + 1))[i - (vs.take i).length]'(by simp [hlen_take, hlen_drop]) =
        (x :: vs.drop (j + 1))[0]'(by simp) := by congr 1
    exact hpeq
  · intro k hk1 hk2
    simp only [List.append_assoc]
    rw [List.getElem_append_right (by rw [hlen_take]; omega)]
    have hpos : 0 < k - (vs.take i).length := by omega
    have h1eq : k - (vs.take i).length = (k - i - 1) + 1 := by omega
    have hpeq1 : ([x] ++ vs.drop (j + 1))[k - (vs.take i).length]'(by simp [hlen_take, hlen_drop]; omega) =
        (x :: vs.drop (j + 1))[(k - i - 1) + 1]'(by simp [hlen_drop]; omega) := by congr 1
    rw [hpeq1, List.getElem_cons_succ, List.getElem_drop]
    congr 1; omega

/-- Properties (i)–(iv) of a minimum-length vine in Case A (`PROOF_R1.md` §2.5, Step 2). -/
theorem exists_min_vine {W : Type*} [Fintype W] {F : SimpleGraph W} (h2 : IsTwoConnected F)
    {P : List W} (hP : IsPathList F P) {r ℓ : ℕ}
    (hr1 : 1 ≤ r) (hrℓ : r ≤ ℓ) (hℓ_hi : ℓ + 2 < P.length) :
    ∃ vs : List (PPath F P), IsVine r ℓ vs ∧
      (∀ i (hi : i + 2 < vs.length), vs[i].b ≤ vs[i + 2].a) ∧
      (∀ hlen2 : 2 ≤ vs.length,
        r ≤ vs[1].a ∧ vs[0].b ≤ ℓ ∧ vs[vs.length - 2].b ≤ ℓ) ∧
      (∀ i (hi : i + 1 < vs.length), vs[i].a < vs[i + 1].a ∧ vs[i].b < vs[i + 1].b) ∧
      (∀ i j, i < j → ∀ (hi : i < vs.length) (hj : j < vs.length),
        ∀ w ∈ vs[i].int, w ∉ vs[j].int) := by
  classical
  obtain ⟨vs0, hvs0⟩ := exists_vine h2 hP hr1 hrℓ hℓ_hi
  let P_len (m : ℕ) : Prop := ∃ vs : List (PPath F P), IsVine r ℓ vs ∧ vs.length = m
  have hEx : ∃ m, P_len m := ⟨vs0.length, vs0, hvs0, rfl⟩
  obtain ⟨vs, hV, hlen⟩ := Nat.find_spec hEx
  have hmin : ∀ vs' : List (PPath F P), IsVine r ℓ vs' → vs.length ≤ vs'.length := fun vs' hV' =>
    hlen ▸ Nat.find_min' hEx ⟨vs', hV', rfl⟩
  have hno_skip : ∀ i (hi : i + 2 < vs.length), vs[i].b ≤ vs[i + 2].a := by
    intro i hi
    by_contra hlt
    have hV' := isVine_eraseIdx_mid hV (p := i + 1) (by omega) (by omega)
      (by simpa using Nat.lt_of_not_le hlt)
    have := hmin (vs.eraseIdx (i + 1)) hV'
    rw [List.length_eraseIdx_of_lt (by omega)] at this; omega
  have hbd_tight : ∀ (_ : 2 ≤ vs.length), r ≤ vs[1].a ∧ vs[vs.length - 2].b ≤ ℓ := by
    intro hlen2
    have hne : vs ≠ [] := List.ne_nil_of_length_pos (by omega)
    constructor
    · by_contra hlt
      let vs' := vs.drop 1
      have hV' : IsVine r ℓ vs' := by
        refine ⟨by simp [vs']; omega, fun h => ?_, fun h => ?_, fun j hj => ?_⟩
        · rw [List.head_eq_getElem_zero]; simp [vs', Nat.lt_of_not_le hlt]
        · rw [List.getLast_eq_getElem h]; simp only [vs', List.getElem_drop, List.length_drop]
          have hpeq : vs[1 + (vs.length - 1 - 1)]'(by omega) = vs[vs.length - 1]'(by omega) := by congr 1; omega
          rw [hpeq]; simpa [List.getLast_eq_getElem hne] using hV.2.2.1 hne
        · simp only [vs', List.getElem_drop, List.length_drop] at hj ⊢
          exact hV.2.2.2 (1 + j) (by omega)
      have := hmin vs' hV'; simp only [vs', List.length_drop] at this; omega
    · by_contra hlt
      let vs' := vs.dropLast
      have hV' : IsVine r ℓ vs' := by
        refine ⟨by simp [vs']; omega, fun h => ?_, fun h => ?_, fun j hj => ?_⟩
        · rw [List.head_eq_getElem_zero]; simp only [vs', List.getElem_dropLast]
          simpa [List.head_eq_getElem_zero] using hV.2.1 hne
        · rw [List.getLast_eq_getElem h]; simp only [vs', List.getElem_dropLast, List.length_dropLast]
          have hpeq : vs[vs.length - 1 - 1]'(by omega) = vs[vs.length - 2]'(by omega) := by congr 1
          rw [hpeq]; exact Nat.lt_of_not_le hlt
        · simp only [vs', List.getElem_dropLast]
          exact hV.2.2.2 j (by simp [vs'] at hj; omega)
      have := hmin vs' hV'; simp only [vs', List.length_dropLast] at this; omega
  have hmono : ∀ i (hi : i + 1 < vs.length), vs[i].a < vs[i + 1].a ∧ vs[i].b < vs[i + 1].b := by
    intro i hi
    have hbd := hbd_tight (by omega)
    have hne : vs ≠ [] := List.ne_nil_of_length_pos (by omega)
    constructor
    · by_cases hi0 : i = 0
      · subst hi0; exact lt_of_lt_of_le (by simpa [List.head_eq_getElem_zero] using hV.2.1 hne) hbd.1
      · by_contra hle
        have hstep := hV.2.2.2 (i - 1) (by omega)
        have hpeq : vs[i - 1 + 1]'(by omega) = vs[i]'(by omega) := by congr 1; omega
        rw [hpeq] at hstep
        have hV' := isVine_eraseIdx_mid hV (p := i) (by omega) hi (by omega)
        have := hmin (vs.eraseIdx i) hV'
        rw [List.length_eraseIdx_of_lt (by omega)] at this; omega
    · by_cases hil : i + 1 = vs.length - 1
      · have hgt := hV.2.2.1 hne
        rw [List.getLast_eq_getElem hne] at hgt
        have hpeq1 : vs[i + 1]'(by omega) = vs[vs.length - 1]'(by omega) := by congr 1
        have hpeq2 : vs[i]'(by omega) = vs[vs.length - 2]'(by omega) := by congr 1; omega
        rw [hpeq1, hpeq2]; exact lt_of_le_of_lt hbd.2 hgt
      · have hns := hno_skip i (by omega)
        have hst := hV.2.2.2 (i + 1) (by omega)
        have h2_eq : vs[i + 1 + 1]'(by omega) = vs[i + 2]'(by omega) := rfl
        rw [h2_eq] at hst
        omega
  have hb0_le : ∀ (_ : 2 ≤ vs.length), vs[0].b ≤ ℓ := by
    intro hlen2
    have hb_rec : ∀ d k (hk : k + 1 < vs.length), vs.length - 2 - k = d → vs[k].b ≤ vs[vs.length - 2].b := by
      intro d; induction d with
      | zero =>
        intro k hk hd
        exact le_of_eq (congrArg PPath.b (by
          have hke : k = vs.length - 2 := by omega
          congr 1))
      | succ d ih =>
        intro k hk hd
        have hk1 := (hmono k (by omega)).2
        have h2 := ih (k + 1) (by omega) (by omega)
        omega
    exact (hb_rec (vs.length - 2) 0 (by omega) rfl).trans (hbd_tight hlen2).2
  have hdisj : ∀ i j, i < j → ∀ (hi : i < vs.length) (hj : j < vs.length),
      ∀ w ∈ vs[i].int, w ∉ vs[j].int := by
    intro i j hij hi hj w hwi hwj
    have hab_mono : ∀ k₁ k₂, k₁ < k₂ → ∀ (hk₁ : k₁ < vs.length) (hk₂ : k₂ < vs.length),
        vs[k₁].a < vs[k₂].a ∧ vs[k₁].b < vs[k₂].b := by
      intro k₁ k₂ hk
      induction hk with
      | refl => intro hk₁ hk₂; exact hmono k₁ hk₂
      | step hlt ih =>
        intro hk₁ hk₂
        have h1 := ih hk₁ (by omega)
        have h2 := hmono _ hk₂
        exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
    have hai_lt_aj : vs[i].a < vs[j].a := (hab_mono i j hij hi hj).1
    have ha_lt_b : vs[i].a < vs[j].b := hai_lt_aj.trans vs[j].ha_lt_b
    have hjb_lt : vs[j].b < P.length := vs[j].hb_lt
    have hai_lt : vs[i].a < P.length := ha_lt_b.trans hjb_lt
    rcases List.mem_iff_append.mp hwi with ⟨s₁, t₁, hi_eq⟩
    rcases List.mem_iff_append.mp hwj with ⟨s₂, t₂, hj_eq⟩
    let u := P[vs[i].a]'hai_lt
    let v := P[vs[j].b]'hjb_lt
    have hc₁ := vs[i].hopen.1
    change (u :: vs[i].int).IsChain F.Adj at hc₁
    rw [hi_eq, ← List.cons_append] at hc₁
    have htake : ((u :: s₁) ++ w :: t₁).take (s₁.length + 2) = (u :: s₁) ++ [w] := by
      rw [List.take_append]
      have hlen_u : (u :: s₁).length = s₁.length + 1 := by simp
      rw [List.take_of_length_le (by omega), hlen_u]
      simp
    have hc₁_pre : ((u :: s₁) ++ [w]).IsChain F.Adj := htake ▸ hc₁.take (s₁.length + 2)
    have hc₁_left : (u :: s₁).IsChain F.Adj := by
      have hdl := hc₁_pre.dropLast
      rw [List.dropLast_concat] at hdl
      exact hdl
    have hadj_w : F.Adj ((u :: s₁).getLast (List.cons_ne_nil _ _)) w := by
      have h1 := List.isChain_iff_getElem.mp hc₁_pre s₁.length (by simp)
      rw [List.getLast_eq_getElem (List.cons_ne_nil _ _)]
      have hg1 : ((u :: s₁) ++ [w])[s₁.length]'(by simp) = (u :: s₁)[s₁.length]'(by simp) :=
        List.getElem_append_left (by simp)
      have hg2 : ((u :: s₁) ++ [w])[s₁.length + 1]'(by simp) = w := by
        rw [List.getElem_append_right (by simp)]; simp
      rw [hg1, hg2] at h1; exact h1
    let ua := P[vs[j].a]'(lt_trans vs[j].ha_lt_b hjb_lt)
    have hc₂ := vs[j].full_isChain
    change ((ua :: vs[j].int) ++ [v]).IsChain F.Adj at hc₂
    rw [hj_eq, ← List.cons_append, List.append_assoc] at hc₂
    have hc₂_right : (w :: (t₂ ++ [v])).IsChain F.Adj := by
      have hd := hc₂.drop (s₂.length + 1)
      rwa [List.drop_left' (by simp : (ua :: s₂).length = s₂.length + 1)] at hd
    have hch_comb : (u :: (s₁ ++ w :: t₂ ++ [v])).IsChain F.Adj := by
      have h1 := hc₁_left.append hc₂_right fun x hx y hy => by
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.mem_some_iff] at hx
        rw [List.head?_cons, Option.mem_some_iff] at hy
        subst hx; subst hy; exact hadj_w
      simpa [List.cons_append, List.append_assoc] using h1
    have hmid_out : ∀ z ∈ s₁ ++ w :: t₂, z ∉ P := by
      intro z hz
      rcases List.mem_append.mp hz with hz1 | hz2
      · exact vs[i].hint_out z (by rw [hi_eq]; exact List.mem_append_left _ hz1)
      · exact vs[j].hint_out z (by rw [hj_eq]; exact List.mem_append_right _ hz2)
    obtain ⟨Q', hQ'a, hQ'b⟩ := ppath_of_mid_chain hP ha_lt_b hjb_lt (s₁ ++ w :: t₂) hmid_out hch_comb
    let vs' := vs.take i ++ [Q'] ++ vs.drop (j + 1)
    obtain ⟨hlen', hget_lo, hget_eq, hget_hi⟩ := getElem_take_append_drop vs hij hj Q'
    have hlen_vs' : vs'.length = vs.length - (j - i) := hlen'
    have hne : vs ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hV' : IsVine r ℓ vs' := by
      refine ⟨by omega, fun h => ?_, fun h => ?_, fun k hk => ?_⟩
      · rw [List.head_eq_getElem_zero]
        by_cases hi0 : i = 0
        · have hpeq : vs'[0]'(by omega) = vs'[i]'(by omega) := by congr 1; exact hi0.symm
          rw [hpeq, hget_eq, hQ'a]
          have hv0 : vs[i] = vs[0]'(by omega) := by congr 1
          rw [hv0]; simpa [List.head_eq_getElem_zero] using hV.2.1 hne
        · rw [hget_lo 0 (by omega)]; simpa [List.head_eq_getElem_zero] using hV.2.1 hne
      · rw [List.getLast_eq_getElem h]
        by_cases hjlast : j + 1 = vs.length
        · have hpeq : vs'[vs'.length - 1]'(by omega) = vs'[i]'(by omega) := by congr 1; omega
          rw [hpeq, hget_eq, hQ'b]
          have hvj : vs[j] = vs[vs.length - 1]'(by omega) := by congr 1; omega
          rw [hvj]; simpa [List.getLast_eq_getElem hne] using hV.2.2.1 hne
        · have hklt : vs'.length - 1 < vs.length - (j - i) := by omega
          rw [hget_hi (vs'.length - 1) (by omega) hklt]
          have hvj : vs[vs'.length - 1 + (j - i)]'(by omega) = vs[vs.length - 1]'(by omega) := by congr 1; omega
          rw [hvj]; simpa [List.getLast_eq_getElem hne] using hV.2.2.1 hne
      · have hk_lt : k + 1 < vs.length - (j - i) := by omega
        by_cases hk1 : k + 1 < i
        · rw [hget_lo (k + 1) hk1, hget_lo k (by omega)]
          exact hV.2.2.2 k (by omega)
        · by_cases hk2 : k + 1 = i
          · have hpeq : vs'[k + 1]'(by omega) = vs'[i]'(by omega) := by congr 1
            rw [hpeq, hget_eq, hQ'a, hget_lo k (by omega)]
            have hv1 : vs[i] = vs[k + 1]'(by omega) := by congr 1; exact hk2.symm
            rw [hv1]; exact hV.2.2.2 k (by omega)
          · by_cases hk3 : k = i
            · rw [hget_hi (k + 1) (by omega) hk_lt]
              have hpeq : vs'[k]'(by omega) = vs'[i]'(by omega) := by congr 1
              rw [hpeq, hget_eq, hQ'b]
              have hv1 : vs[k + 1 + (j - i)]'(by omega) = vs[j + 1]'(by omega) := by congr 1; omega
              rw [hv1]; exact hV.2.2.2 j (by omega)
            · rw [hget_hi (k + 1) (by omega) hk_lt, hget_hi k (by omega) (by omega)]
              have hv1 : vs[k + 1 + (j - i)]'(by omega) = vs[(k + (j - i)) + 1]'(by omega) := by congr 1; omega
              rw [hv1]; exact hV.2.2.2 (k + (j - i)) (by omega)
    have hle := hmin vs' hV'
    omega
  exact ⟨vs, hV, hno_skip, fun h => ⟨(hbd_tight h).1, hb0_le h, (hbd_tight h).2⟩, hmono, hdisj⟩

end

end KGLow
