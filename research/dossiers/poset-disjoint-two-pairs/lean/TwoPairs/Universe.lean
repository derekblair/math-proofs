import TwoPairs.Cutoff
import TwoPairs.Classify
import TwoPairs.CensusAll

/-!
# Every admissible profile has a balanced pair (Theorem 2.4)

`hasBal_of_profileOK : ProfileOK l u → HasBal l u`.  Delete the `min(l_{b₁}, l_{c₁})` chain
elements below all of `Q` (ordinal-sum normalization, Lemma 4.1) and, if necessary, exchange `B`
and `C`, so that `l_{b₁} = 0` (Definition 4.2).  A normalized profile without a balanced pair
satisfies the cutoff `u q ≤ l q + 8`, hence lies in the census universe (Lemma 4.4), where the
kernel-checked census `censusOk_eq_true` and the classifier soundness `classify_sound` produce a
balanced pair after all.
-/

namespace TwoPairs

open Census

theorem allFromR_spec {f : ℕ → Bool} {k a : ℕ} (h : allFromR f k a = true) {i : ℕ}
    (h1 : a ≤ i) (h2 : i < a + k) : f i = true := by
  induction k generalizing a with
  | zero => omega
  | succ k ih =>
    have h' : (f a && allFromR f k (a + 1)) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h'.1
    · exact ih h'.2 (by omega) (by omega)

/-- Every profile of the normalized census universe is classified (Lemma 4.4 + census). -/
theorem classify_of_universe {lb lc ld ub u2 uc u4 : ℕ} (hub : ub ≤ 8) (hlc : lc ≤ ub)
    (hld1 : lc ≤ ld) (hld2 : ld ≤ ub) (huc1 : lc ≤ uc) (huc2 : uc ≤ lc + 8) (hlb : lb ≤ uc)
    (hu21 : lb ≤ u2) (hu22 : ub ≤ u2) (hu23 : u2 ≤ lb + 8) (hu41 : ld ≤ u4) (hu42 : uc ≤ u4)
    (hu43 : u4 ≤ ld + 8) : classify 0 lb lc ld ub u2 uc u4 = true := by
  have h1 := allFromR_spec censusOk_eq_true (i := ub) (Nat.zero_le _) (by unfold W; omega)
  have h2 := allFromR_spec h1 (i := lc) (Nat.zero_le _) (by omega)
  have h3 := allFromR_spec h2 (i := ld) hld1 (by omega)
  have h4 := allFromR_spec h3 (i := uc) huc1 (by unfold W; omega)
  have h5 := allFromR_spec h4 (i := lb) (Nat.zero_le _) (by omega)
  have h6 := allFromR_spec h5 (i := u2) (by rw [mx_eq]; omega) (by rw [mx_eq]; unfold W; omega)
  exact allFromR_spec h6 (i := u4) (by rw [mx_eq]; omega) (by rw [mx_eq]; unfold W; omega)

/-- A normalized profile (`l_{b₁} = 0`) has a balanced pair. -/
theorem hasBal_of_normalized {l u : Fin 4 → ℕ} (hP : ProfileOK l u) (h0 : l 0 = 0) :
    HasBal l u := by
  by_contra hb
  have hc := cutoff hP hb
  obtain ⟨hlu, h1, h2, h3, h4, h5, h6⟩ := hP
  have := hc 0; have := hc 1; have := hc 2; have := hc 3
  have := hlu 0; have := hlu 1; have := hlu 2; have := hlu 3
  refine hb (classify_sound l u ?_)
  rw [h0]
  exact classify_of_universe (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem profileOK_shift {k : ℕ} {l u : Fin 4 → ℕ} (hP : ProfileOK l u) (hk : ∀ i, k ≤ l i) :
    ProfileOK (shiftV k l) (shiftV k u) := by
  obtain ⟨hlu, h1, h2, h3, h4, h5, h6⟩ := hP
  have := hk 0; have := hk 1; have := hk 2; have := hk 3
  have := hlu 0; have := hlu 1; have := hlu 2; have := hlu 3
  refine ⟨fun i => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [shiftV]; have := hlu i; omega
  all_goals simp only [shiftV]; omega

/-- Every admissible profile has an extension (every finite poset has a linear extension). -/
theorem ext_pos {l u : Fin 4 → ℕ} (hP : ProfileOK l u) : 0 < ext l u := by
  obtain ⟨hlu, h1, h2, h3, h4, h5, h6⟩ := hP
  have := hlu 0; have := hlu 1; have := hlu 2; have := hlu 3
  refine Finset.card_pos.2 ⟨(0, 0, ![l 0, l 1, max (l 1) (l 2), max (max (l 1) (l 2)) (l 3)]), ?_⟩
  rw [mem_X']
  unfold Valid
  rw [v4_0, v4_1, v4_2, v4_3]
  omega

/-- **Theorem 2.4.** Every admissible profile has a balanced pair (via Corollary 4.3). -/
theorem hasBal_of_profileOK {l u : Fin 4 → ℕ} (hP : ProfileOK l u) : HasBal l u := by
  have hk : ∀ i, min (l 0) (l 2) ≤ l i := by
    have := hP.2.1; have := hP.2.2.2.1
    intro i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
  have hku : ∀ i, min (l 0) (l 2) ≤ u i := fun i => (hk i).trans (hP.1 i)
  refine hasBal_of_shift hk hku ?_
  have hP' := profileOK_shift hP hk
  rcases le_total (l 0) (l 2) with h | h
  · exact hasBal_of_normalized hP' (by simp only [shiftV]; omega)
  · exact hasBal_of_swap
      (hasBal_of_normalized (profileOK_swap hP') (by simp only [swapV, shiftV, v4_0]; omega))

end TwoPairs
