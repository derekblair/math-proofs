import MathProofs.Erdos86.Barriers.WalshFourier

/-!
# Almost integer-valued functions and spectral support (Green–Sanders, §3)

Section 3 of Green and Sanders, *Boolean functions with small spectral norm* (GAFA 18 (2008);
numbering of arXiv:math/0605524v2), on `V ι = 𝔽₂^ι`. Here a frequency subgroup `W` plays the
role of their `H^⊥`, so that `proj W` is their `ψ_H` (`WalshFourier.proj_eq_avg`).

* `SpecSupp f W η`: every coset `r + W` with `r ∉ W` carries Fourier mass at most `η`
  (their Definition 3.3, "`η`-spectrally supported").
* `exists_specSupp`: Lemma 3.4. Adjoining at most `k` frequencies, where `anorm f < k η`, makes
  `f` spectrally supported; each adjoined frequency at most halves `W^⊥`.
* `anorm_proj_mul_sub_le`: Lemma 3.5, `‖ψ(fg) − ψ(f)ψ(g)‖_A ≤ η ‖g‖_A`.
* `almostInt_proj`: Proposition 3.7. If `f` is `ε`-almost integer-valued, `‖f‖_A ≤ M` and `f` is
  `η`-spectrally supported on `W` with `η ≤ ε`, then `proj W f` is `C(M) ε`-almost
  integer-valued. The polynomial of their Lemma 3.6 is replaced by the unnormalized product
  `∏_{|j| ≤ d} (t − j)` (`abs_prod_le_of_near`, `abs_sub_round_le_prod`); only the constant changes.
-/

namespace MathProofs.Erdos86.Barriers.GreenSanders

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### Spectral support -/

/-- The Fourier mass of `f` on a set of frequencies. -/
noncomputable def mass (f : V ι → ℝ) (S : Finset (V ι)) : ℝ := ∑ s ∈ S, |fhat f s|

/-- The coset `r + W` of a frequency subgroup. -/
def coset (W : Sub ι) (r : V ι) : Finset (V ι) := univ.filter fun s => s + r ∈ W.carrier

/-- **`η`-spectral support** (Green–Sanders, Definition 3.3): every coset `r + W` with `r ∉ W`
carries Fourier mass at most `η`. -/
def SpecSupp (f : V ι → ℝ) (W : Sub ι) (η : ℝ) : Prop :=
  ∀ r, r ∉ W.carrier → mass f (coset W r) ≤ η

/-- Fourier mass is nonnegative. -/
lemma mass_nonneg (f : V ι → ℝ) (S : Finset (V ι)) : 0 ≤ mass f S :=
  sum_nonneg fun _ _ => abs_nonneg _

/-- The Fourier mass on any set of frequencies is at most the algebra norm. -/
lemma mass_le_anorm (f : V ι → ℝ) (S : Finset (V ι)) : mass f S ≤ anorm f :=
  sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ => abs_nonneg _

/-- Fourier mass is monotone in the set of frequencies. -/
lemma mass_mono (f : V ι → ℝ) {S T : Finset (V ι)} (h : S ⊆ T) : mass f S ≤ mass f T :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => abs_nonneg _

/-- **Finding the spectral support** (Green–Sanders, Lemma 3.4). -/
theorem exists_specSupp (f : V ι → ℝ) {η : ℝ} :
    ∀ (k : ℕ) (W₀ : Sub ι), anorm f - mass f W₀.carrier < k * η →
      ∃ W : Sub ι, W₀.carrier ⊆ W.carrier ∧ SpecSupp f W η ∧
        (ann W₀).carrier.card ≤ 2 ^ k * (ann W).carrier.card := by
  intro k
  induction k with
  | zero =>
    intro W₀ h
    have := mass_le_anorm f W₀.carrier
    simp only [CharP.cast_eq_zero, zero_mul] at h
    linarith
  | succ k ih =>
    intro W₀ h
    by_cases hS : SpecSupp f W₀ η
    · refine ⟨W₀, subset_refl _, hS, ?_⟩
      have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      nlinarith
    · obtain ⟨r, hr⟩ := not_forall.mp hS
      obtain ⟨hrW, hmass⟩ := not_imp.mp hr
      have hmass' : η < mass f (coset W₀ r) := not_le.mp hmass
      set W₁ := W₀.adjoin r with hW₁
      have hdisj : Disjoint W₀.carrier (coset W₀ r) := by
        refine disjoint_left.2 fun s hs hs' => hrW ?_
        have := W₀.add_mem _ hs _ (mem_filter.1 hs').2
        rwa [← add_assoc, add_self_V, zero_add] at this
      have hsub : W₀.carrier ∪ coset W₀ r ⊆ W₁.carrier := by
        intro s hs
        rcases mem_union.1 hs with hs | hs
        · exact W₀.subset_adjoin r hs
        · exact mem_filter.2 ⟨mem_univ _, Or.inr (mem_filter.1 hs).2⟩
      have hW₁mass : mass f W₀.carrier + mass f (coset W₀ r) ≤ mass f W₁.carrier := by
        have := mass_mono f hsub
        rwa [mass, sum_union hdisj] at this
      have h' : anorm f - mass f W₁.carrier < k * η := by
        push_cast at h
        linarith
      obtain ⟨W, hW₁W, hW, hcard⟩ := ih W₁ h'
      refine ⟨W, (W₀.subset_adjoin r).trans hW₁W, hW, ?_⟩
      have h2 := card_ann_adjoin W₀ r
      calc (ann W₀).carrier.card ≤ 2 * (ann W₁).carrier.card := h2
        _ ≤ 2 * (2 ^ k * (ann W).carrier.card) := Nat.mul_le_mul_left 2 hcard
        _ = 2 ^ (k + 1) * (ann W).carrier.card := by ring

/-- Subtracting a constant does not change spectral support. -/
lemma specSupp_sub_const {f : V ι → ℝ} {W : Sub ι} {η : ℝ} (hf : SpecSupp f W η) (c : ℝ) :
    SpecSupp (fun x => f x - c) W η := by
  intro r hr
  have h : mass (fun x => f x - c) (coset W r) = mass f (coset W r) := by
    refine sum_congr rfl fun s hs => ?_
    have hs0 : s ≠ 0 := by
      rintro rfl
      exact hr (by simpa using (mem_filter.1 hs).2)
    simp [fhat_sub, fhat_const, hs0]
  rw [h]
  exact hf r hr

/-- The Fourier mass of `f` on the coset `t + W`, written as a sum over `W`. -/
lemma mass_coset_eq (f : V ι → ℝ) (W : Sub ι) (t : V ι) :
    ∑ r ∈ W.carrier, |fhat f (t + r)| = mass f (coset W t) := by
  refine sum_nbij' (fun r => t + r) (fun s => s + t) (fun r hr => ?_) (fun s hs => ?_)
    (fun r _ => ?_) (fun s _ => ?_) (fun r _ => rfl)
  · refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rwa [add_comm t r, add_add_cancel_V]
  · exact (mem_filter.1 hs).2
  · rw [add_comm t r, add_add_cancel_V]
  · rw [add_comm s t, ← add_assoc, add_self_V, zero_add]

/-- **`ψ_H` is an approximate homomorphism** (Green–Sanders, Lemma 3.5). -/
theorem anorm_proj_mul_sub_le {f : V ι → ℝ} {W : Sub ι} {η : ℝ} (hf : SpecSupp f W η)
    (hη : 0 ≤ η) (g : V ι → ℝ) :
    anorm (fun x => proj W (fun y => f y * g y) x - proj W f x * proj W g x) ≤ η * anorm g := by
  set D := fun x => proj W (fun y => f y * g y) x - proj W f x * proj W g x with hDdef
  have hD : ∀ r, fhat D r = if r ∈ W.carrier then
      ∑ t, (if t ∈ W.carrier then 0 else fhat f (t + r) * fhat g t) else 0 := by
    intro r
    rw [hDdef, fhat_sub, fhat_proj, fhat_mul, fhat_mul]
    simp only [fhat_proj]
    by_cases hr : r ∈ W.carrier
    · simp only [hr, ite_true]
      rw [← sum_sub_distrib]
      refine (Fintype.sum_equiv (Equiv.addRight r) _ _ fun s => ?_).trans rfl
      simp only [Equiv.coe_addRight, add_add_cancel_V]
      by_cases hs : s + r ∈ W.carrier
      · have hs' : s ∈ W.carrier := (W.add_mem_iff hr).1 hs
        simp [hs, hs']
      · have hs' : s ∉ W.carrier := fun h => hs (W.add_mem _ h _ hr)
        simp [hs, hs']
    · simp only [hr, ite_false, zero_sub, neg_eq_zero]
      refine sum_eq_zero fun s _ => ?_
      by_cases hs : s ∈ W.carrier
      · have hsr : s + r ∉ W.carrier := fun h => hr ((W.add_mem_iff hs).1 (by rwa [add_comm]))
        simp [hsr]
      · simp [hs]
  have hsum : anorm D = ∑ r ∈ W.carrier,
      |∑ t, (if t ∈ W.carrier then 0 else fhat f (t + r) * fhat g t)| := by
    rw [anorm]
    simp only [hD, apply_ite, abs_zero]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  rw [hsum]
  calc ∑ r ∈ W.carrier, |∑ t, (if t ∈ W.carrier then 0 else fhat f (t + r) * fhat g t)|
      ≤ ∑ r ∈ W.carrier, ∑ t, (if t ∈ W.carrier then 0 else |fhat f (t + r)| * |fhat g t|) := by
        refine sum_le_sum fun r _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_)
        split_ifs <;> simp [abs_mul]
    _ = ∑ t, (if t ∈ W.carrier then 0 else |fhat g t| * ∑ r ∈ W.carrier, |fhat f (t + r)|) := by
        rw [sum_comm]
        refine sum_congr rfl fun t _ => ?_
        split_ifs
        · simp
        · rw [mul_sum]
          exact sum_congr rfl fun r _ => mul_comm _ _
    _ ≤ ∑ t, |fhat g t| * η := by
        refine sum_le_sum fun t _ => ?_
        split_ifs with ht
        · exact mul_nonneg (abs_nonneg _) hη
        · rw [mass_coset_eq]
          exact mul_le_mul_of_nonneg_left (hf t ht) (abs_nonneg _)
    _ = η * anorm g := by
        rw [anorm, mul_sum]
        exact sum_congr rfl fun t _ => mul_comm _ _

/-! ### Products of shifted copies -/

/-- `x ↦ ∏_{j < K} (g(x) − c_j)`. -/
noncomputable def prodSub (g : V ι → ℝ) (c : ℕ → ℝ) (K : ℕ) : V ι → ℝ :=
  fun x => ∏ j ∈ range K, (g x - c j)

omit [Fintype ι] [DecidableEq ι] in
/-- One more factor of `prodSub`. -/
lemma prodSub_succ (g : V ι → ℝ) (c : ℕ → ℝ) (K : ℕ) :
    prodSub g c (K + 1) = fun x => prodSub g c K x * (g x - c K) := by
  funext x
  simp only [prodSub, prod_range_succ]

/-- `‖∏_{j < K} (g − c_j)‖_A ≤ (‖g‖_A + d)^K` when every `|c_j| ≤ d`. -/
lemma anorm_prodSub_le (g : V ι → ℝ) (c : ℕ → ℝ) {d : ℝ} (hc : ∀ j, |c j| ≤ d) (K : ℕ) :
    anorm (prodSub g c K) ≤ (anorm g + d) ^ K := by
  induction K with
  | zero =>
    have : prodSub g c 0 = fun _ => 1 := by funext x; simp [prodSub]
    rw [this, anorm_const]
    simp
  | succ K ih =>
    rw [prodSub_succ, pow_succ]
    refine (anorm_mul_le _ _).trans (mul_le_mul ih ?_ (anorm_nonneg _) ?_)
    · exact (anorm_sub_const_le g (c K)).trans (by linarith [hc K])
    · exact (anorm_nonneg _).trans ih

/-- Iterating Lemma 3.5 along a product of `K` shifted copies of `f`. -/
theorem anorm_proj_prodSub_sub_le {f : V ι → ℝ} {W : Sub ι} {η M d : ℝ} (hf : SpecSupp f W η)
    (hη : 0 ≤ η) (hfM : anorm f ≤ M) (hM1 : 1 ≤ M + d) (c : ℕ → ℝ) (hc : ∀ j, |c j| ≤ d)
    (K : ℕ) :
    anorm (fun x => proj W (prodSub f c K) x - prodSub (proj W f) c K x) ≤
      K * η * (M + d) ^ K := by
  induction K with
  | zero =>
    have h0 : (fun x => proj W (prodSub f c 0) x - prodSub (proj W f) c 0 x) = fun _ => 0 := by
      funext x
      have : prodSub f c 0 = fun _ => 1 := by funext y; simp [prodSub]
      simp [this, proj_const, prodSub]
    rw [h0, anorm_const]
    simp
  | succ K ih =>
    set P := prodSub f c K
    set Q := prodSub (proj W f) c K
    have hsplit : (fun x => proj W (prodSub f c (K + 1)) x - prodSub (proj W f) c (K + 1) x) =
        fun x => (proj W (fun y => (f y - c K) * P y) x - proj W (fun y => f y - c K) x *
          proj W P x) + (proj W f x - c K) * (proj W P x - Q x) := by
      funext x
      rw [prodSub_succ, prodSub_succ, proj_sub_const]
      have : (fun y => prodSub f c K y * (f y - c K)) = fun y => (f y - c K) * P y := by
        funext y; ring
      rw [this]
      ring
    rw [hsplit]
    have hP : anorm P ≤ (M + d) ^ K :=
      (anorm_prodSub_le f c hc K).trans (pow_le_pow_left₀ (by
        linarith [anorm_nonneg f, abs_nonneg (c 0), hc 0]) (by linarith) K)
    have h1 := anorm_proj_mul_sub_le (specSupp_sub_const hf (c K)) hη P
    have h2 : anorm (fun x => (proj W f x - c K) * (proj W P x - Q x)) ≤
        (M + d) * (K * η * (M + d) ^ K) := by
      refine (anorm_mul_le _ _).trans (mul_le_mul ?_ ih (anorm_nonneg _) (by linarith))
      exact (anorm_sub_const_le _ _).trans (by linarith [anorm_proj_le W f, hc K])
    have hpow : (M + d) ^ K ≤ (M + d) ^ (K + 1) := pow_le_pow_right₀ hM1 (Nat.le_succ K)
    calc anorm (fun x => (proj W (fun y => (f y - c K) * P y) x - proj W (fun y => f y - c K) x *
          proj W P x) + (proj W f x - c K) * (proj W P x - Q x))
        ≤ η * anorm P + (M + d) * (K * η * (M + d) ^ K) :=
          (anorm_add_le _ _).trans (add_le_add h1 h2)
      _ ≤ η * (M + d) ^ (K + 1) + K * η * (M + d) ^ (K + 1) := by
          have e : (M + d) * (K * η * (M + d) ^ K) = K * η * (M + d) ^ (K + 1) := by ring
          rw [e]
          exact add_le_add (mul_le_mul_of_nonneg_left (hP.trans hpow) hη) le_rfl
      _ = ((K + 1 : ℕ) : ℝ) * η * (M + d) ^ (K + 1) := by push_cast; ring

/-! ### The product polynomial -/

/-- The integers `-d, …, d`, listed as `j - d` for `j < 2d + 1`. -/
def shiftInt (d : ℕ) (j : ℕ) : ℝ := (j : ℝ) - d

/-- The integers `-d, …, d` have absolute value at most `d`. -/
lemma abs_shiftInt_le (d : ℕ) {j : ℕ} (hj : j < 2 * d + 1) : |shiftInt d j| ≤ d := by
  rw [shiftInt, abs_le]
  have : (j : ℝ) ≤ 2 * d := by exact_mod_cast Nat.lt_succ_iff.mp hj
  constructor <;> linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

/-- The index of the integer `z` (with `|z| ≤ d`) in the list `shiftInt d`. -/
lemma exists_index (d : ℕ) {z : ℤ} (hz : |z| ≤ d) :
    ∃ j0 ∈ range (2 * d + 1), shiftInt d j0 = z := by
  have hz' := abs_le.1 hz
  refine ⟨(z + d).toNat, mem_range.2 ?_, ?_⟩
  · have : (z + d).toNat ≤ 2 * d := by omega
    omega
  · have h0 : ((z + d).toNat : ℤ) = z + d := Int.toNat_of_nonneg (by omega)
    rw [shiftInt]
    have : (((z + d).toNat : ℕ) : ℝ) = ((z : ℝ) + d) := by exact_mod_cast h0
    rw [this]
    ring

/-- Near an integer of size at most `d`, the product is small. -/
lemma abs_prod_le_of_near (d : ℕ) {t ε : ℝ} {z : ℤ} (hz : |z| ≤ d) (htz : |t - z| ≤ ε)
    (hε : ε ≤ 1) :
    |∏ j ∈ range (2 * d + 1), (t - shiftInt d j)| ≤ ε * (2 * d + 1) ^ (2 * d) := by
  obtain ⟨j0, hj0, hc⟩ := exists_index d hz
  rw [abs_prod, ← mul_prod_erase _ _ hj0, hc]
  have hbound : ∀ j ∈ (range (2 * d + 1)).erase j0, |t - shiftInt d j| ≤ 2 * d + 1 := by
    intro j hj
    have hj' := mem_range.1 (mem_of_mem_erase hj)
    have h1 := abs_shiftInt_le d hj'
    have h2 : |(z : ℝ)| ≤ d := by exact_mod_cast hz
    calc |t - shiftInt d j| ≤ |t - z| + |(z : ℝ) - shiftInt d j| := abs_sub_le _ _ _
      _ ≤ ε + (|(z : ℝ)| + |shiftInt d j|) := add_le_add htz (abs_sub _ _)
      _ ≤ 2 * d + 1 := by linarith
  have hprod : ∏ j ∈ (range (2 * d + 1)).erase j0, |t - shiftInt d j| ≤
      (2 * d + 1 : ℝ) ^ (2 * d) := by
    calc ∏ j ∈ (range (2 * d + 1)).erase j0, |t - shiftInt d j|
        ≤ ∏ _j ∈ (range (2 * d + 1)).erase j0, (2 * d + 1 : ℝ) :=
          prod_le_prod₀ (fun _ _ => abs_nonneg _) hbound
      _ = (2 * d + 1 : ℝ) ^ (2 * d) := by
          rw [prod_const, card_erase_of_mem hj0, card_range]
          congr 1
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans htz
  exact mul_le_mul htz hprod (prod_nonneg fun _ _ => abs_nonneg _) hε0

/-- Conversely, on `[-d, d]` the distance to the nearest integer is controlled by the product. -/
lemma abs_sub_round_le_prod (d : ℕ) {t : ℝ} (ht : |t| ≤ d) :
    |t - round t| ≤ 4 ^ d * |∏ j ∈ range (2 * d + 1), (t - shiftInt d j)| := by
  have hr := abs_sub_round t
  have hz : |round t| ≤ (d : ℤ) := by
    have h1 : |((round t : ℤ) : ℝ)| ≤ d + 1 / 2 := by
      calc |((round t : ℤ) : ℝ)| ≤ |t| + |t - round t| := by
            have := abs_sub_abs_le_abs_sub (round t : ℝ) t
            rw [abs_sub_comm] at this
            linarith
        _ ≤ d + 1 / 2 := add_le_add ht hr
    have h2 : ((|round t| : ℤ) : ℝ) < d + 1 := by rw [Int.cast_abs]; linarith
    have h3 : |round t| < (d : ℤ) + 1 := by exact_mod_cast h2
    omega
  obtain ⟨j0, hj0, hc⟩ := exists_index d hz
  rw [abs_prod, ← mul_prod_erase _ _ hj0, hc]
  have hbound : ∀ j ∈ (range (2 * d + 1)).erase j0, (1 / 2 : ℝ) ≤ |t - shiftInt d j| := by
    intro j hj
    have hne : j ≠ j0 := ne_of_mem_erase hj
    have hint : shiftInt d j - shiftInt d j0 = ((j : ℤ) - j0 : ℤ) := by
      simp [shiftInt]
    have hne' : ((j : ℤ) - j0 : ℤ) ≠ 0 := by
      intro h; apply hne; omega
    have h1 : (1 : ℝ) ≤ |shiftInt d j - shiftInt d j0| := by
      rw [hint, ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hne'
    rw [hc] at h1
    have htri := abs_sub_le (shiftInt d j) t (round t : ℝ)
    rw [abs_sub_comm (shiftInt d j) t] at htri
    linarith
  have hprod : (1 / 2 : ℝ) ^ (2 * d) ≤ ∏ j ∈ (range (2 * d + 1)).erase j0, |t - shiftInt d j| := by
    calc (1 / 2 : ℝ) ^ (2 * d) = ∏ _j ∈ (range (2 * d + 1)).erase j0, (1 / 2 : ℝ) := by
          rw [prod_const, card_erase_of_mem hj0, card_range]
          congr 1
      _ ≤ ∏ j ∈ (range (2 * d + 1)).erase j0, |t - shiftInt d j| :=
          prod_le_prod₀ (fun _ _ => by norm_num) hbound
  have h4 : (4 : ℝ) ^ d * (1 / 2) ^ (2 * d) = 1 := by
    rw [pow_mul, ← mul_pow]; norm_num
  calc |t - round t| = 4 ^ d * (1 / 2) ^ (2 * d) * |t - round t| := by rw [h4, one_mul]
    _ ≤ 4 ^ d * ((∏ j ∈ (range (2 * d + 1)).erase j0, |t - shiftInt d j|) * |t - round t|) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hprod (abs_nonneg _)) (by positivity)
    _ = 4 ^ d * (|t - round t| * ∏ j ∈ (range (2 * d + 1)).erase j0, |t - shiftInt d j|) := by
        ring

/-! ### Almost integer-valued functions -/

/-- `f` is `ε`-almost integer-valued (Green–Sanders, Definition 3.1): every value lies within `ε`
of an integer. -/
def AlmostInt (ε : ℝ) (f : V ι → ℝ) : Prop := ∀ x, |f x - round (f x)| ≤ ε

omit [Fintype ι] [DecidableEq ι] in
/-- A function within `ε` of an integer at every point is `ε`-almost integer-valued. -/
lemma almostInt_of_near {ε : ℝ} {f : V ι → ℝ} (h : ∀ x, ∃ z : ℤ, |f x - z| ≤ ε) :
    AlmostInt ε f := fun x => by
  obtain ⟨z, hz⟩ := h x
  exact (round_le (f x) z).trans hz

omit [Fintype ι] [DecidableEq ι] in
/-- Almost integer-valuedness is monotone in `ε`. -/
lemma AlmostInt.mono {ε ε' : ℝ} {f : V ι → ℝ} (h : AlmostInt ε f) (hε : ε ≤ ε') :
    AlmostInt ε' f := fun x => (h x).trans hε

omit [Fintype ι] [DecidableEq ι] in
/-- The difference of two almost integer-valued functions. -/
lemma AlmostInt.sub {ε ε' : ℝ} {f g : V ι → ℝ} (hf : AlmostInt ε f) (hg : AlmostInt ε' g) :
    AlmostInt (ε + ε') (fun x => f x - g x) := almostInt_of_near fun x =>
  ⟨round (f x) - round (g x), by
    push_cast
    calc |f x - g x - (round (f x) - round (g x))|
        = |(f x - round (f x)) - (g x - round (g x))| := by ring_nf
      _ ≤ |f x - round (f x)| + |g x - round (g x)| := abs_sub _ _
      _ ≤ ε + ε' := add_le_add (hf x) (hg x)⟩

/-- The constant of Proposition 3.7 for algebra norm at most `M`. -/
noncomputable def piConst (M : ℝ) : ℝ :=
  4 ^ ⌈M⌉₊ * ((2 * ⌈M⌉₊ + 1) ^ (2 * ⌈M⌉₊) + (2 * ⌈M⌉₊ + 1) * (M + ⌈M⌉₊ + 1) ^ (2 * ⌈M⌉₊ + 1))

/-- The constant of Proposition 3.7 is positive. -/
lemma piConst_pos {M : ℝ} (hM : 0 ≤ M) : 0 < piConst M := by
  unfold piConst
  have : (0 : ℝ) < M + ⌈M⌉₊ + 1 := by positivity
  positivity

/-- **`ψ_H` preserves almost integer-valued functions** (Green–Sanders, Proposition 3.7). -/
theorem almostInt_proj {f : V ι → ℝ} {W : Sub ι} {ε η M : ℝ} (hM : 0 ≤ M) (hfM : anorm f ≤ M)
    (hε : ε ≤ 1 / 2) (hη0 : 0 ≤ η) (hηε : η ≤ ε) (hf : AlmostInt ε f) (hW : SpecSupp f W η) :
    AlmostInt (piConst M * ε) (proj W f) := by
  set d := ⌈M⌉₊ with hd
  have hMd : M ≤ d := Nat.le_ceil M
  set c : ℕ → ℝ := fun j => if j < 2 * d + 1 then shiftInt d j else 0 with hcdef
  have hc : ∀ j, |c j| ≤ d := by
    intro j
    simp only [hcdef]
    split_ifs with hj
    · exact abs_shiftInt_le d hj
    · simp
  have hcr : ∀ (g : V ι → ℝ) x, prodSub g c (2 * d + 1) x =
      ∏ j ∈ range (2 * d + 1), (g x - shiftInt d j) := by
    intro g x
    refine prod_congr rfl fun j hj => ?_
    have hj' := mem_range.1 hj
    simp only [hcdef, hj', ite_true]
  -- the product is small at every value of `f`
  have hsmall : ∀ y, |prodSub f c (2 * d + 1) y| ≤ ε * (2 * d + 1) ^ (2 * d) := by
    intro y
    rw [hcr]
    have hfy : |f y| ≤ M := (abs_le_anorm f y).trans hfM
    have hz : |round (f y)| ≤ (d : ℤ) := by
      have h1 : |((round (f y) : ℤ) : ℝ)| ≤ d + 1 / 2 := by
        calc |((round (f y) : ℤ) : ℝ)| ≤ |f y| + |f y - round (f y)| := by
              have := abs_sub_abs_le_abs_sub (round (f y) : ℝ) (f y)
              rw [abs_sub_comm] at this
              linarith
          _ ≤ d + 1 / 2 := add_le_add (hfy.trans hMd) ((hf y).trans hε)
      have h2 : ((|round (f y)| : ℤ) : ℝ) < d + 1 := by rw [Int.cast_abs]; linarith
      have h3 : |round (f y)| < (d : ℤ) + 1 := by exact_mod_cast h2
      omega
    exact abs_prod_le_of_near d hz (hf y) (by linarith)
  have hM1 : 1 ≤ (M + d + 1) := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hc' : ∀ j, |c j| ≤ (d : ℝ) + 1 := fun j => (hc j).trans (by linarith)
  have happrox := anorm_proj_prodSub_sub_le hW hη0 hfM (by linarith) c hc' (2 * d + 1)
  intro x
  have hpx : |proj W f x| ≤ d :=
    ((abs_le_anorm _ x).trans ((anorm_proj_le W f).trans hfM)).trans hMd
  have hprod : |∏ j ∈ range (2 * d + 1), (proj W f x - shiftInt d j)| ≤
      ε * (2 * d + 1) ^ (2 * d) + (2 * d + 1 : ℕ) * η * (M + (d + 1)) ^ (2 * d + 1) := by
    rw [← hcr]
    have h1 : |proj W (prodSub f c (2 * d + 1)) x| ≤ ε * (2 * d + 1) ^ (2 * d) :=
      abs_proj_le W hsmall x
    have h2 := (abs_le_anorm _ x).trans happrox
    calc |prodSub (proj W f) c (2 * d + 1) x|
        = |proj W (prodSub f c (2 * d + 1)) x -
          (proj W (prodSub f c (2 * d + 1)) x - prodSub (proj W f) c (2 * d + 1) x)| := by
          rw [sub_sub_cancel]
      _ ≤ |proj W (prodSub f c (2 * d + 1)) x| +
          |proj W (prodSub f c (2 * d + 1)) x - prodSub (proj W f) c (2 * d + 1) x| :=
          abs_sub _ _
      _ ≤ _ := add_le_add h1 h2
  have key := abs_sub_round_le_prod d hpx
  have hpow : (M + (d + 1)) ^ (2 * d + 1) = (M + d + 1) ^ (2 * d + 1) := by ring
  calc |proj W f x - round (proj W f x)|
      ≤ 4 ^ d * (ε * (2 * d + 1) ^ (2 * d) +
          (2 * d + 1 : ℕ) * η * (M + (d + 1)) ^ (2 * d + 1)) :=
        key.trans (mul_le_mul_of_nonneg_left hprod (by positivity))
    _ ≤ 4 ^ d * (ε * (2 * d + 1) ^ (2 * d) +
          (2 * d + 1 : ℕ) * ε * (M + d + 1) ^ (2 * d + 1)) := by
        rw [hpow]
        refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by positivity)
        have : (0 : ℝ) ≤ (M + d + 1) ^ (2 * d + 1) := by positivity
        have h2 : (0 : ℝ) ≤ ((2 * d + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith [mul_le_mul_of_nonneg_left hηε (mul_nonneg h2 this)]
    _ = piConst M * ε := by
        rw [piConst, ← hd]
        push_cast
        ring

/-- The complementary part `f − ψ_H f` is almost integer-valued as well. -/
theorem almostInt_sub_proj {f : V ι → ℝ} {W : Sub ι} {ε η M : ℝ} (hM : 0 ≤ M)
    (hfM : anorm f ≤ M) (hε : ε ≤ 1 / 2) (hη0 : 0 ≤ η) (hηε : η ≤ ε) (hf : AlmostInt ε f)
    (hW : SpecSupp f W η) :
    AlmostInt (ε + piConst M * ε) (fun x => f x - proj W f x) :=
  hf.sub (almostInt_proj hM hfM hε hη0 hηε hf hW)

end MathProofs.Erdos86.Barriers.GreenSanders
