import MathProofs.StrongCliqueBound.KGLow.Woodall_VineMin

/-!
  #4e `KGLow.Woodall_VineAlt`: Alternating vine walk definitions (`altStart`, `altEnd`, `altWalk`),
  their invariant `altWalk_spec`, and disjointness/index bounds `altWalk_pair_props`.
-/

namespace KGLow

open SimpleGraph

section

/-- Start P-index of step `k` in an alternating vine walk (`a₀` at `k=0`, `r` at `k=1`, `b_{k-2}` otherwise). -/
def altStart {W : Type*} {F : SimpleGraph W} {P : List W} (vs : List (PPath F P)) (r k : ℕ) : ℕ :=
  if k = 0 then if h : 0 < vs.length then vs[0].a else 0
  else if k = 1 then r
  else if h : k - 2 < vs.length then vs[k - 2].b else 0

/-- Target P-index of alternating vine walk starting at step `k`. -/
def altEnd {W : Type*} {F : SimpleGraph W} {P : List W} (vs : List (PPath F P)) (ℓ k : ℕ) : ℕ :=
  if h : (vs.length - k) % 2 = 1 ∧ k < vs.length then vs[vs.length - 1].b else ℓ

/-- Alternating half-open vine walk starting at step `k` from vertex `P[altStart vs r k]`. -/
def altWalk {W : Type*} {F : SimpleGraph W} (P : List W) (vs : List (PPath F P)) (r ℓ k : ℕ) : List W :=
  if hk : k < vs.length then
    let seg := pathSegOpen P (altStart vs r k) vs[k].a ++
      (P[vs[k].a]'(by have := vs[k].ha_lt_b; have := vs[k].hb_lt; omega) :: vs[k].int)
    if hk1 : k + 1 < vs.length then seg ++ altWalk P vs r ℓ (k + 2) else seg
  else
    pathSegOpen P (altStart vs r k) ℓ
termination_by vs.length - k

lemma isOpenWalk_congr_ends {W : Type*} {F : SimpleGraph W} {u₁ u₂ v₁ v₂ : W} {L : List W}
    (hu : u₁ = u₂) (hv : v₁ = v₂) (h : IsOpenWalk F u₁ v₁ L) : IsOpenWalk F u₂ v₂ L := by
  subst hu; subst hv; exact h

/-- Exact invariant of `altWalk P vs r ℓ k`: half-open walk, `Nodup`, and P-index / internal bounds. -/
lemma altWalk_spec {W : Type*} {F : SimpleGraph W} {P : List W} (hP : IsPathList F P)
    {vs : List (PPath F P)} {r ℓ : ℕ} (hV : IsVine r ℓ vs) (hrℓ : r ≤ ℓ) (hℓ_lt : ℓ < P.length)
    (hns : ∀ i (hi : i + 2 < vs.length), vs[i].b ≤ vs[i + 2].a)
    (hbd : ∀ (_ : 2 ≤ vs.length), r ≤ vs[1].a ∧ vs[0].b ≤ ℓ ∧ vs[vs.length - 2].b ≤ ℓ)
    (hmono : ∀ i (hi : i + 1 < vs.length), vs[i].a < vs[i + 1].a ∧ vs[i].b < vs[i + 1].b)
    (hdisj : ∀ i j, i < j → ∀ (hi : i < vs.length) (hj : j < vs.length),
      ∀ w ∈ vs[i].int, w ∉ vs[j].int) :
    ∀ k (_hk : k ≤ vs.length),
      ∃ hstart : altStart vs r k < P.length,
      ∃ hend : altEnd vs ℓ k < P.length,
        IsOpenWalk F (P[altStart vs r k]'hstart) (P[altEnd vs ℓ k]'hend) (altWalk P vs r ℓ k) ∧
        (altWalk P vs r ℓ k).Nodup ∧
        ∀ z ∈ altWalk P vs r ℓ k,
          (∃ m, m ≥ k ∧ m % 2 = k % 2 ∧ ∃ hm : m < vs.length, z ∈ vs[m].int) ∨
          (∃ j, ∃ hj : j < P.length, z = P[j] ∧
            ∃ m, m ≥ k ∧ m % 2 = k % 2 ∧ m ≤ vs.length ∧
              altStart vs r m ≤ j ∧
              (∀ hm : m < vs.length, j ≤ vs[m].a) ∧
              (vs.length ≤ m → j < ℓ)) := by
  have hb_mono : ∀ k₁ k₂, k₁ ≤ k₂ → ∀ (hk₁ : k₁ < vs.length) (hk₂ : k₂ < vs.length),
      vs[k₁].b ≤ vs[k₂].b := by
    intro k₁ k₂ hle
    induction hle with
    | refl => intro _ _; exact le_rfl
    | step hlt ih => intro hk₁ hk₂; exact (ih hk₁ (by omega)).trans (Nat.le_of_lt (hmono _ hk₂).2)
  have halt_lt_P : ∀ m, m ≤ vs.length → altStart vs r m < P.length := by
    intro m hm
    rcases eq_or_ne m 0 with rfl | hm0
    · have h0 : 0 < vs.length := hV.1
      simp only [altStart, ↓reduceIte, h0, ↓reduceDIte]
      have ha_lt := (vs[0]'h0).ha_lt_b
      have hb_lt := (vs[0]'h0).hb_lt
      omega
    · rcases eq_or_ne m 1 with rfl | hm1
      · simp only [altStart, hm0, ↓reduceIte]; omega
      · have hm2 : m - 2 < vs.length := by omega
        simp only [altStart, hm0, ↓reduceIte, hm1, hm2, ↓reduceDIte]
        exact vs[m - 2].hb_lt
  have hstart_le : ∀ k (hk : k < vs.length), altStart vs r k ≤ vs[k].a := by
    intro k hk
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [altStart, hk]
    · rcases eq_or_ne k 1 with rfl | hk1
      · simp only [altStart, Nat.one_ne_zero, ↓reduceIte]; exact (hbd (by omega)).1
      · have hk2 : k - 2 < vs.length := by omega
        simp only [altStart, hk0, ↓reduceIte, hk1, hk2, ↓reduceDIte]
        have h1 := hns (k - 2) (by omega)
        have hpeq : vs[k - 2 + 2]'(by omega) = vs[k]'hk := by congr 1; omega
        rwa [hpeq] at h1
  have halt_end_lt : ∀ k, k ≤ vs.length → altEnd vs ℓ k < P.length := by
    intro k hk
    by_cases hcond : (vs.length - k) % 2 = 1 ∧ k < vs.length
    · rw [altEnd, dite_eq_left hcond]; exact vs[vs.length - 1].hb_lt
    · rw [altEnd, dite_eq_right hcond]; exact hℓ_lt
  have hmain : ∀ d k (hk : k ≤ vs.length), vs.length - k = d →
      ∃ hstart : altStart vs r k < P.length,
      ∃ hend : altEnd vs ℓ k < P.length,
        IsOpenWalk F (P[altStart vs r k]'hstart) (P[altEnd vs ℓ k]'hend) (altWalk P vs r ℓ k) ∧
        (altWalk P vs r ℓ k).Nodup ∧
        ∀ z ∈ altWalk P vs r ℓ k,
          (∃ m, m ≥ k ∧ m % 2 = k % 2 ∧ ∃ hm : m < vs.length, z ∈ vs[m].int) ∨
          (∃ j, ∃ hj : j < P.length, z = P[j] ∧
            ∃ m, m ≥ k ∧ m % 2 = k % 2 ∧ m ≤ vs.length ∧
              altStart vs r m ≤ j ∧
              (∀ hm : m < vs.length, j ≤ vs[m].a) ∧
              (vs.length ≤ m → j < ℓ)) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro k hk_le hd
      have hstart := halt_lt_P k hk_le
      have hend := halt_end_lt k hk_le
      refine ⟨hstart, hend, ?_⟩
      by_cases hk : k < vs.length
      · have hst_le := hstart_le k hk
        have hka_lt : vs[k].a < P.length := (vs[k].ha_lt_b).trans vs[k].hb_lt
        let L_pre := pathSegOpen P (altStart vs r k) vs[k].a
        let L_q := P[vs[k].a]'hka_lt :: vs[k].int
        let seg := L_pre ++ L_q
        have hw_seg : IsOpenWalk F (P[altStart vs r k]'hstart) (P[vs[k].b]'vs[k].hb_lt) seg :=
          isOpenWalk_append (pathSegOpen_isOpenWalk hP hst_le hka_lt) vs[k].hopen
        have hnd_seg : seg.Nodup := by
          rw [List.nodup_append]
          refine ⟨pathSegOpen_nodup hP.2.1 _ _, vs[k].openFwd_nodup, fun z₁ hz1 z₂ hz2 hEq => ?_⟩
          rw [mem_pathSegOpen_iff P hst_le (by omega)] at hz1
          rcases hz1 with ⟨j, hj, _, hj_lt, rfl⟩
          rw [← hEq] at hz2
          rcases List.mem_cons.mp hz2 with hEq0 | hz_int
          · have := (hP.2.1.getElem_inj_iff).mp hEq0; omega
          · exact vs[k].hint_out _ hz_int (List.getElem_mem hj)
        have hmem_seg : ∀ z ∈ seg, z ∈ vs[k].int ∨
            (∃ j, ∃ _ : j < P.length, z = P[j] ∧ altStart vs r k ≤ j ∧ j ≤ vs[k].a) := by
          intro z hz
          rcases List.mem_append.mp hz with h1 | h2
          · rw [mem_pathSegOpen_iff P hst_le (by omega)] at h1
            rcases h1 with ⟨j, hj, hj1, hj2, hzj⟩
            exact Or.inr ⟨j, hj, hzj, hj1, by omega⟩
          · rcases List.mem_cons.mp h2 with rfl | h2'
            · exact Or.inr ⟨vs[k].a, hka_lt, rfl, hst_le, le_rfl⟩
            · exact Or.inl h2'
        by_cases hk1 : k + 1 < vs.length
        · obtain ⟨hstart2, hend2, hw2, hnd2, hmem2⟩ :=
            ih (vs.length - (k + 2)) (by omega) (k + 2) (by omega) rfl
          have hs2_eq : altStart vs r (k + 2) = vs[k].b := by
            simp only [altStart, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
              show k + 2 ≠ 1 by omega, show k + 2 - 2 < vs.length by omega, ↓reduceDIte]
            congr 1
          have he2_eq : altEnd vs ℓ (k + 2) = altEnd vs ℓ k := by
            by_cases h2 : k + 2 < vs.length
            · by_cases hmod : (vs.length - (k + 2)) % 2 = 1
              · have hc1 : (vs.length - (k + 2)) % 2 = 1 ∧ k + 2 < vs.length := ⟨hmod, h2⟩
                have hc2 : (vs.length - k) % 2 = 1 ∧ k < vs.length := ⟨by omega, hk⟩
                rw [altEnd, dite_eq_left hc1, altEnd, dite_eq_left hc2]
              · have hc1 : ¬ ((vs.length - (k + 2)) % 2 = 1 ∧ k + 2 < vs.length) := fun h => hmod h.1
                have hc2 : ¬ ((vs.length - k) % 2 = 1 ∧ k < vs.length) := fun h => hmod (by omega)
                rw [altEnd, dite_eq_right hc1, altEnd, dite_eq_right hc2]
            · have hc1 : ¬ ((vs.length - (k + 2)) % 2 = 1 ∧ k + 2 < vs.length) := fun h => h2 h.2
              have hc2 : ¬ ((vs.length - k) % 2 = 1 ∧ k < vs.length) := fun h => by omega
              rw [altEnd, dite_eq_right hc1, altEnd, dite_eq_right hc2]
          have halt_eq : altWalk P vs r ℓ k = seg ++ altWalk P vs r ℓ (k + 2) := by
            rw [altWalk]; simp [hk, hk1, seg, L_pre, L_q]
          rw [halt_eq]
          have hw2' : IsOpenWalk F (P[vs[k].b]'vs[k].hb_lt) (P[altEnd vs ℓ k]'hend)
              (altWalk P vs r ℓ (k + 2)) :=
            isOpenWalk_congr_ends (by congr 1) (by congr 1) hw2
          refine ⟨isOpenWalk_append hw_seg hw2', ?_, ?_⟩
          · rw [List.nodup_append]
            refine ⟨hnd_seg, hnd2, fun z₁ hz1 z₂ hz2 hEq => ?_⟩
            rw [hEq] at hz1
            rcases hmem_seg z₂ hz1 with hzq | ⟨j, hj, hzj, _, hja⟩
            · rcases hmem2 z₂ hz2 with ⟨m, _, _, hm_lt, hzm⟩ | ⟨j, hj, hzj, _⟩
              · exact hdisj k m (by omega) hk hm_lt z₂ hzq hzm
              · subst hzj; exact vs[k].hint_out _ hzq (List.getElem_mem hj)
            · subst hzj
              rcases hmem2 _ hz2 with ⟨m, _, _, hm_lt, hzm⟩ | ⟨j', hj', heq', m, hmk, _, hm_le, hm_st, _, _⟩
              · exact vs[m].hint_out _ hzm (List.getElem_mem hj)
              · have := (hP.2.1.getElem_inj_iff).mp heq'
                have hm2_lt : m - 2 < vs.length := by omega
                have hs_eq : altStart vs r m = vs[m - 2].b := by
                  simp only [altStart, show m ≠ 0 by omega, show m ≠ 1 by omega, hm2_lt, ↓reduceIte, ↓reduceDIte]
                have hb_le := hb_mono k (m - 2) (by omega) hk hm2_lt
                have := vs[k].ha_lt_b
                omega
          · intro z hz
            rcases List.mem_append.mp hz with h1 | h2
            · rcases hmem_seg z h1 with hz_int | ⟨j, hj, hzj, hj1, hj2⟩
              · exact Or.inl ⟨k, le_rfl, rfl, hk, hz_int⟩
              · exact Or.inr ⟨j, hj, hzj, k, le_rfl, rfl, hk_le, hj1, fun _ => hj2, fun hge => by omega⟩
            · rcases hmem2 z h2 with ⟨m, hm1, hm2, hm_lt, hzm⟩ | ⟨j, hj, hzj, m, hm1, hm2, hm_le, hm3, hm4, hm5⟩
              · exact Or.inl ⟨m, by omega, by omega, hm_lt, hzm⟩
              · exact Or.inr ⟨j, hj, hzj, m, by omega, by omega, hm_le, hm3, hm4, hm5⟩
        · have heq_end : altEnd vs ℓ k = vs[k].b := by
            have hcond : (vs.length - k) % 2 = 1 ∧ k < vs.length := ⟨by omega, hk⟩
            rw [altEnd, dite_eq_left hcond]
            exact congrArg PPath.b (by congr 1; omega)
          have halt_eq : altWalk P vs r ℓ k = seg := by
            rw [altWalk]; simp [hk, hk1, seg, L_pre, L_q]
          rw [halt_eq]
          refine ⟨isOpenWalk_congr_ends rfl (by congr 1; exact heq_end.symm) hw_seg, hnd_seg, fun z hz => ?_⟩
          rcases hmem_seg z hz with hz_int | ⟨j, hj, hzj, hj1, hj2⟩
          · exact Or.inl ⟨k, le_rfl, rfl, hk, hz_int⟩
          · exact Or.inr ⟨j, hj, hzj, k, le_rfl, rfl, hk_le, hj1, fun _ => hj2, fun hge => by omega⟩
      · have he_eq : altEnd vs ℓ k = ℓ := by
          have hnot : ¬ ((vs.length - k) % 2 = 1 ∧ k < vs.length) := fun h => hk h.2
          simp only [altEnd, hnot, ↓reduceDIte]
        have hs_le : altStart vs r k ≤ ℓ := by
          have hlen1 : 1 ≤ vs.length := hV.1
          by_cases hk1 : k = 1
          · simp [altStart, hk1, hrℓ]
          · have h2 : 2 ≤ vs.length := by omega
            have hk2 : k - 2 = vs.length - 2 := by omega
            simp only [altStart, show k ≠ 0 by omega, hk1, ↓reduceIte, show k - 2 < vs.length by omega, ↓reduceDIte]
            have hpeq : vs[k - 2]'(by omega) = vs[vs.length - 2]'(by omega) := by congr 1
            rw [hpeq]; exact (hbd h2).2.2
        have halt_eq : altWalk P vs r ℓ k = pathSegOpen P (altStart vs r k) ℓ := by
          rw [altWalk]; simp [hk]
        rw [halt_eq]
        have hw_base : IsOpenWalk F (P[altStart vs r k]'hstart) (P[altEnd vs ℓ k]'hend)
            (pathSegOpen P (altStart vs r k) ℓ) :=
          isOpenWalk_congr_ends rfl (by congr 1; exact he_eq.symm) (pathSegOpen_isOpenWalk hP hs_le hℓ_lt)
        refine ⟨hw_base, pathSegOpen_nodup hP.2.1 _ _, fun z hz => ?_⟩
        rw [mem_pathSegOpen_iff P hs_le (by omega)] at hz
        rcases hz with ⟨j, hj, hj1, hj2, hzj⟩
        exact Or.inr ⟨j, hj, hzj, k, le_rfl, rfl, hk_le, hj1, fun h => by omega, fun _ => hj2⟩
  intro k hk; exact hmain (vs.length - k) k hk rfl

/-- Disjointness and strict P-index bounds for `Π₁` (`k=0`) and `Π₂` (`k=1`). -/
lemma altWalk_pair_props {W : Type*} {F : SimpleGraph W} {P : List W} (hP : IsPathList F P)
    {vs : List (PPath F P)} {r ℓ : ℕ} (hV : IsVine r ℓ vs) (hrℓ : r ≤ ℓ) (hℓ_lt : ℓ < P.length)
    (hns : ∀ i (hi : i + 2 < vs.length), vs[i].b ≤ vs[i + 2].a)
    (hbd : ∀ (_ : 2 ≤ vs.length), r ≤ vs[1].a ∧ vs[0].b ≤ ℓ ∧ vs[vs.length - 2].b ≤ ℓ)
    (hmono : ∀ i (hi : i + 1 < vs.length), vs[i].a < vs[i + 1].a ∧ vs[i].b < vs[i + 1].b)
    (hdisj : ∀ i j, i < j → ∀ (hi : i < vs.length) (hj : j < vs.length),
      ∀ w ∈ vs[i].int, w ∉ vs[j].int) :
    let L₁ := altWalk P vs r ℓ 0
    let L₂ := altWalk P vs r ℓ 1
    L₁ ≠ [] ∧
    (∀ z ∈ L₁, (∃ m, ∃ _ : m < vs.length, z ∈ vs[m].int) ∨ (∃ j, ∃ _ : j < P.length, z = P[j] ∧ j < ℓ)) ∧
    (∀ z ∈ L₂, (∃ m, ∃ _ : m < vs.length, z ∈ vs[m].int) ∨
      (∃ j, ∃ _ : j < P.length, z = P[j] ∧ r ≤ j ∧ j < ℓ)) ∧
    (∀ z ∈ L₁, z ≠ P[(vs[0]'hV.1).a]'(by have := (vs[0]'hV.1).ha_lt_b; have := (vs[0]'hV.1).hb_lt; omega) →
      (∃ m, ∃ _ : m < vs.length, z ∈ vs[m].int) ∨ (∃ j, ∃ _ : j < P.length, z = P[j] ∧ r ≤ j ∧ j < ℓ)) ∧
    (∀ z₁ ∈ L₁, z₁ ∉ L₂) := by
  intro L₁ L₂
  have hL₁_ne : L₁ ≠ [] := by
    dsimp only [L₁]; rw [altWalk, dite_eq_left (show 0 < vs.length from hV.1)]
    split_ifs
    · exact List.append_ne_nil_of_left_ne_nil
        (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) _
    · exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  obtain ⟨_, _, _, _, hmem1⟩ := altWalk_spec hP hV hrℓ hℓ_lt hns hbd hmono hdisj 0 (Nat.zero_le _)
  obtain ⟨_, _, _, _, hmem2⟩ := altWalk_spec hP hV hrℓ hℓ_lt hns hbd hmono hdisj 1 hV.1
  have hb_mono : ∀ k₁ k₂, k₁ ≤ k₂ → ∀ (hk₁ : k₁ < vs.length) (hk₂ : k₂ < vs.length),
      vs[k₁].b ≤ vs[k₂].b := by
    intro k₁ k₂ hle
    induction hle with
    | refl => intro _ _; exact le_rfl
    | step hlt ih => intro hk₁ hk₂; exact (ih hk₁ (by omega)).trans (Nat.le_of_lt (hmono _ hk₂).2)
  have hb_le_ℓ : ∀ m (hm : m + 1 < vs.length), vs[m].b ≤ ℓ := fun m hm =>
    (hb_mono m (vs.length - 2) (by omega) (by omega) (by omega)).trans (hbd (by omega)).2.2
  have ha_lt_ℓ : ∀ m (hm : m < vs.length), vs[m].a < ℓ := fun m hm => by
    rcases eq_or_ne m 0 with rfl | hm0
    · exact lt_of_lt_of_le (by simpa [List.head_eq_getElem_zero] using hV.2.1 (List.ne_nil_of_length_pos hV.1)) hrℓ
    · have hst := hV.2.2.2 (m - 1) (by omega)
      have hpeq : vs[m - 1 + 1]'(by omega) = vs[m]'hm := by congr 1; omega
      rw [hpeq] at hst
      exact lt_of_lt_of_le hst (hb_le_ℓ (m - 1) (by omega))
  have h1_bd : ∀ {z}, z ∈ L₁ → (∃ m, ∃ _ : m < vs.length, z ∈ vs[m].int) ∨
      (∃ j, ∃ _ : j < P.length, z = P[j] ∧ j < ℓ) := by
    intro z hz
    rcases hmem1 z hz with ⟨m, _, _, hm_lt, hzm⟩ | ⟨j, hj, hzj, m, _, _, hm_le, _, hm_hi, hm_end⟩
    · exact Or.inl ⟨m, hm_lt, hzm⟩
    · by_cases hm_lt : m < vs.length
      · exact Or.inr ⟨j, hj, hzj, lt_of_le_of_lt (hm_hi hm_lt) (ha_lt_ℓ m hm_lt)⟩
      · exact Or.inr ⟨j, hj, hzj, hm_end (by omega)⟩
  have hr_le_start : ∀ m, 1 ≤ m → m ≤ vs.length → m ≠ 0 → r ≤ altStart vs r m := fun m hm1 hm_le hm0 => by
    rcases eq_or_ne m 1 with rfl | hm1ne
    · simp [altStart]
    · have hm2_lt : m - 2 < vs.length := by omega
      simp only [altStart, hm0, ↓reduceIte, hm1ne, hm2_lt, ↓reduceDIte]
      have h2 : 2 ≤ vs.length := by omega
      exact le_trans ((hbd h2).1.trans (Nat.le_of_lt (hV.2.2.2 0 h2))) (hb_mono 0 (m - 2) (by omega) hV.1 hm2_lt)
  have h2_bd : ∀ {z}, z ∈ L₂ → (∃ m, ∃ _ : m < vs.length, z ∈ vs[m].int) ∨
      (∃ j, ∃ _ : j < P.length, z = P[j] ∧ r ≤ j ∧ j < ℓ) := by
    intro z hz
    rcases hmem2 z hz with ⟨m, _, _, hm_lt, hzm⟩ | ⟨j, hj, hzj, m, hm1, _, hm_le, hm_lo, hm_hi, hm_end⟩
    · exact Or.inl ⟨m, hm_lt, hzm⟩
    · have hj_lt : j < ℓ := by
        by_cases hm_lt : m < vs.length
        · exact lt_of_le_of_lt (hm_hi hm_lt) (ha_lt_ℓ m hm_lt)
        · exact hm_end (by omega)
      exact Or.inr ⟨j, hj, hzj, (hr_le_start m hm1 hm_le (by omega)).trans hm_lo, hj_lt⟩
  have h1_tail : ∀ z ∈ L₁,
      z ≠ P[(vs[0]'hV.1).a]'(by have := (vs[0]'hV.1).ha_lt_b; have := (vs[0]'hV.1).hb_lt; omega) →
      (∃ m, ∃ _ : m < vs.length, z ∈ vs[m].int) ∨ (∃ j, ∃ _ : j < P.length, z = P[j] ∧ r ≤ j ∧ j < ℓ) := by
    intro z hz hne0
    rcases hmem1 z hz with ⟨m, _, _, hm_lt, hzm⟩ | ⟨j, hj, hzj, m, _, hm_even, hm_le, hm_lo, hm_hi, hm_end⟩
    · exact Or.inl ⟨m, hm_lt, hzm⟩
    · have hj_lt : j < ℓ := by
        by_cases hm_lt : m < vs.length
        · exact lt_of_le_of_lt (hm_hi hm_lt) (ha_lt_ℓ m hm_lt)
        · exact hm_end (by omega)
      by_cases hm0 : m = 0
      · subst hm0
        have h0 : 0 < vs.length := hV.1
        simp only [altStart, ↓reduceIte, h0, ↓reduceDIte] at hm_lo
        have hj0 := hm_hi h0
        have hj_eq : j = (vs[0]'h0).a := by omega
        subst hj_eq; exact absurd hzj hne0
      · exact Or.inr ⟨j, hj, hzj, (hr_le_start m (by omega) hm_le hm0).trans hm_lo, hj_lt⟩
  refine ⟨hL₁_ne, fun z hz => h1_bd hz, fun z hz => h2_bd hz, h1_tail, fun z hz1 hz2 => ?_⟩
  rcases hmem1 z hz1 with ⟨m₁, _, hm1_par, hm1_lt, hzm1⟩ | ⟨j₁, hj₁, hzj₁, m₁, _, hm1_par, hm1_le, hm1_lo, hm1_hi, _⟩
  · rcases hmem2 z hz2 with ⟨m₂, _, hm2_par, hm2_lt, hzm2⟩ | ⟨j₂, hj₂, hzj₂, _⟩
    · have hne_m : m₁ ≠ m₂ := by omega
      rcases lt_or_gt_of_ne hne_m with hlt | hlt
      · exact hdisj m₁ m₂ hlt hm1_lt hm2_lt z hzm1 hzm2
      · exact hdisj m₂ m₁ hlt hm2_lt hm1_lt z hzm2 hzm1
    · rw [hzj₂] at hzm1; exact vs[m₁].hint_out _ hzm1 (List.getElem_mem hj₂)
  · rcases hmem2 z hz2 with ⟨m₂, _, _, hm2_lt, hzm2⟩ | ⟨j₂, hj₂, hzj₂, m₂, hm2_ge1, hm2_par, hm2_le, hm2_lo, hm2_hi, _⟩
    · rw [hzj₁] at hzm2; exact vs[m₂].hint_out _ hzm2 (List.getElem_mem hj₁)
    · have hj_eq := (hP.2.1.getElem_inj_iff).mp (hzj₁.symm.trans hzj₂)
      have hne_m : m₁ ≠ m₂ := by omega
      rcases lt_or_gt_of_ne hne_m with hlt | hlt
      · have hm1_lt : m₁ < vs.length := by omega
        have hj1_hi := hm1_hi hm1_lt
        by_cases hm1_0 : m₁ = 0
        · subst hm1_0
          rcases h2_bd hz2 with ⟨m, _, hzm⟩ | ⟨j', _, heq', hrj', _⟩
          · rw [hzj₁] at hzm; exact vs[m].hint_out _ hzm (List.getElem_mem hj₁)
          · have := (hP.2.1.getElem_inj_iff).mp (hzj₁.symm.trans heq')
            have ha0 := by simpa [List.head_eq_getElem_zero] using hV.2.1 (List.ne_nil_of_length_pos hV.1)
            omega
        · have hm2_sub : m₂ - 2 < vs.length := by omega
          have hm1_sub : m₁ - 1 < vs.length := by omega
          have hst := hV.2.2.2 (m₁ - 1) (by omega)
          have hpeq : vs[m₁ - 1 + 1]'(by omega) = vs[m₁]'hm1_lt := by congr 1; omega
          rw [hpeq] at hst
          have hbm := hb_mono (m₁ - 1) (m₂ - 2) (by omega) hm1_sub hm2_sub
          have hs_eq : altStart vs r m₂ = vs[m₂ - 2].b := by
            simp only [altStart, show m₂ ≠ 0 by omega, show m₂ ≠ 1 by omega, hm2_sub, ↓reduceIte, ↓reduceDIte]
          rw [hs_eq] at hm2_lo
          omega
      · have hm2_lt : m₂ < vs.length := by omega
        have hj2_hi := hm2_hi hm2_lt
        have hm1_sub : m₁ - 2 < vs.length := by omega
        have hm2_sub : m₂ - 1 < vs.length := by omega
        have hst := hV.2.2.2 (m₂ - 1) (by omega)
        have hpeq : vs[m₂ - 1 + 1]'(by omega) = vs[m₂]'hm2_lt := by congr 1; omega
        rw [hpeq] at hst
        have hbm := hb_mono (m₂ - 1) (m₁ - 2) (by omega) hm2_sub hm1_sub
        have hs_eq : altStart vs r m₁ = vs[m₁ - 2].b := by
          simp only [altStart, show m₁ ≠ 0 by omega, show m₁ ≠ 1 by omega, hm1_sub, ↓reduceIte, ↓reduceDIte]
        rw [hs_eq] at hm1_lo
        omega

end

end KGLow
