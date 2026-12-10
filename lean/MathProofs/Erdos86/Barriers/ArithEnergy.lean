import MathProofs.Erdos86.Barriers.SubgroupConcentration
import MathProofs.Erdos86.Barriers.BalogSzemerediGowers

/-!
# Arithmetic connectedness forces large additive energy

The first step of the proof of Green–Sanders Lemma 5.3 (numbering of arXiv:math/0605524v2): an
`m`-arithmetically connected set `A ⊆ 𝔽₂^ι` with `0 ∉ A` and `|A| ≥ 2^{m+1}` has additive energy
`Σ_d r_A(d)² ≥ |A|³ / 4^{m+1}` (`energy_of_arithConnected`).

As in their proof, every `m`-tuple `x` of elements of `A` satisfies a relation: some `S` with
`|S| ≥ 2` has `Σ_{i ∈ S} xᵢ ∈ {0} ∪ A` (`exists_relation`). The relations are counted with the
character sums `Â(r) = Σ_{a ∈ A} (-1)^{r · a}` (`card_sum_mem_eq`): for each `S` the tuples with
`Σ_S x = 0` number at most `|A|^{m-1}`, and those with `Σ_S x ∈ A` at most
`|A|^{m-2} Σ_r |Â(r)|³ / |V|`. Hence `Σ_r |Â(r)|³ ≥ |V| |A|² / 2^{m+1}`, and Cauchy–Schwarz with
`Σ_r Â(r)² = |V| |A|` and `Σ_r Â(r)⁴ = |V| Σ_d r_A(d)²` gives the energy bound. Green and Sanders
pigeonhole on the length of the relation instead; the bound is the same up to the constant.
-/

namespace MathProofs.Erdos86.Barriers.GreenSanders

open Finset

/-- `cˢ aᵗ ≤ |c|ᵏ a^{s - k + t}` when `|c| ≤ a` and `k ≤ s`. -/
lemma pow_mul_pow_le_of_abs_le {c a : ℝ} (hca : |c| ≤ a) {k s t : ℕ} (hks : k ≤ s) :
    c ^ s * a ^ t ≤ |c| ^ k * a ^ (s - k + t) := by
  have ha : 0 ≤ a := (abs_nonneg c).trans hca
  calc c ^ s * a ^ t ≤ |c| ^ s * a ^ t :=
        mul_le_mul_of_nonneg_right ((le_abs_self _).trans (abs_pow c s).le) (pow_nonneg ha t)
    _ = |c| ^ k * (|c| ^ (s - k) * a ^ t) := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hks]
    _ ≤ |c| ^ k * (a ^ (s - k) * a ^ t) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg c) hca _) (pow_nonneg ha t))
          (pow_nonneg (abs_nonneg c) k)
    _ = |c| ^ k * a ^ (s - k + t) := by rw [pow_add]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Characters turn sums into products. -/
lemma chi_sum {α : Type} (r : V ι) (s : Finset α) (f : α → V ι) :
    chi r (∑ i ∈ s, f i) = ∏ i ∈ s, chi r (f i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [sum_empty, prod_empty, chi_zero_right]
  · intro a s ha ih
    rw [sum_insert ha, prod_insert ha, chi_add_right, ih]

/-- The character sum `Â(r) = Σ_{a ∈ A} (-1)^{r · a}`. -/
noncomputable def charSum (A : Finset (V ι)) (r : V ι) : ℝ := ∑ a ∈ A, chi r a

omit [DecidableEq ι] in
/-- `|Â(r)| ≤ |A|`. -/
lemma abs_charSum_le (A : Finset (V ι)) (r : V ι) : |charSum A r| ≤ A.card := by
  calc |charSum A r| ≤ ∑ a ∈ A, |chi r a| := abs_sum_le_sum_abs _ _
    _ = A.card := by simp only [abs_chi, sum_const, nsmul_eq_mul, mul_one]

/-- **Parseval** for `Â`. -/
lemma sum_charSum_sq (A : Finset (V ι)) :
    ∑ r, charSum A r ^ 2 = Fintype.card (V ι) * A.card := by
  have h := sum_sq_charSum A fun _ => (1 : ℝ)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
  exact h

/-- `Â(r)² = Σ_d r_A(d) (-1)^{r · d}`. -/
lemma charSum_sq (A : Finset (V ι)) (r : V ι) :
    charSum A r ^ 2 = ∑ d, (repr2 A d : ℝ) * chi r d := by
  have h1 : ∀ a, (∑ d, if a + d ∈ A then chi r d else 0) = chi r a * charSum A r := by
    intro a
    rw [charSum, mul_sum]
    calc (∑ d, if a + d ∈ A then chi r d else 0)
        = ∑ b, if b ∈ A then chi r (a + b) else 0 :=
          (sum_add_left a fun d => if a + d ∈ A then chi r d else 0).symm.trans
            (sum_congr rfl fun b _ => by rw [← add_assoc, add_self_V, zero_add])
      _ = ∑ b ∈ A, chi r (a + b) := by rw [sum_ite_mem, univ_inter]
      _ = ∑ b ∈ A, chi r a * chi r b := sum_congr rfl fun b _ => chi_add_right r a b
  calc charSum A r ^ 2 = ∑ a ∈ A, chi r a * charSum A r := by rw [sq, charSum, sum_mul]
    _ = ∑ a ∈ A, ∑ d, if a + d ∈ A then chi r d else 0 := sum_congr rfl fun a _ => (h1 a).symm
    _ = ∑ d, (repr2 A d : ℝ) * chi r d := by
        rw [sum_comm]
        refine sum_congr rfl fun d _ => ?_
        rw [repr2, ← sum_boole, sum_mul]
        exact sum_congr rfl fun a _ => by split_ifs <;> simp

/-- **The energy as a fourth moment**: `Σ_r Â(r)⁴ = |V| Σ_d r_A(d)²`. -/
lemma sum_charSum_pow_four (A : Finset (V ι)) :
    ∑ r, charSum A r ^ 4 = Fintype.card (V ι) * ∑ d, (repr2 A d : ℝ) ^ 2 := by
  rw [← sum_sq_charSum univ fun d => (repr2 A d : ℝ)]
  refine sum_congr rfl fun r _ => ?_
  rw [← charSum_sq]
  ring

/-- **Counting relations with characters**: the `m`-tuples of `A` with `Σ_{i ∈ S} xᵢ ∈ Y`. -/
lemma card_sum_mem_eq (A Y : Finset (V ι)) (m : ℕ) (S : Finset (Fin m)) :
    (Fintype.card (V ι) : ℝ) *
        (((Fintype.piFinset fun _ : Fin m => A).filter fun x => ∑ i ∈ S, x i ∈ Y).card : ℝ) =
      ∑ r, charSum Y r * charSum A r ^ S.card * (A.card : ℝ) ^ (m - S.card) := by
  have hprod : ∀ r : V ι, ∑ x ∈ Fintype.piFinset (fun _ : Fin m => A), ∏ i ∈ S, chi r (x i) =
      charSum A r ^ S.card * (A.card : ℝ) ^ (m - S.card) := by
    intro r
    calc ∑ x ∈ Fintype.piFinset (fun _ : Fin m => A), ∏ i ∈ S, chi r (x i)
        = ∑ x ∈ Fintype.piFinset (fun _ : Fin m => A),
            ∏ i, (if i ∈ S then chi r (x i) else 1) :=
          sum_congr rfl fun x _ => by rw [prod_ite_mem, univ_inter]
      _ = ∏ i : Fin m, ∑ a ∈ A, (if i ∈ S then chi r a else 1) :=
          (prod_univ_sum (fun _ : Fin m => A) (fun i a => if i ∈ S then chi r a else 1)).symm
      _ = ∏ i : Fin m, (if i ∈ S then charSum A r else (A.card : ℝ)) :=
          prod_congr rfl fun i _ => by
            split_ifs
            · rfl
            · rw [sum_const, nsmul_eq_mul, mul_one]
      _ = charSum A r ^ S.card * (A.card : ℝ) ^ (m - S.card) := by
          rw [prod_ite, prod_const, prod_const]
          have h1 : (univ.filter fun i : Fin m => i ∈ S).card = S.card := by
            rw [filter_mem_eq_inter, univ_inter]
          have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) (· ∈ S)
          rw [card_univ, Fintype.card_fin, h1] at h2
          rw [h1, show (univ.filter fun i : Fin m => ¬ i ∈ S).card = m - S.card by omega]
  have key : ∀ x : Fin m → V ι,
      (Fintype.card (V ι) : ℝ) * (if ∑ i ∈ S, x i ∈ Y then 1 else 0) =
        ∑ r, charSum Y r * ∏ i ∈ S, chi r (x i) := by
    intro x
    simp_rw [← chi_sum, charSum, sum_mul]
    rw [sum_comm]
    simp_rw [sum_chi_mul_chi]
    rw [sum_ite_eq']
    split_ifs <;> simp
  calc (Fintype.card (V ι) : ℝ) *
        (((Fintype.piFinset fun _ : Fin m => A).filter fun x => ∑ i ∈ S, x i ∈ Y).card : ℝ)
      = ∑ x ∈ Fintype.piFinset (fun _ : Fin m => A),
          (Fintype.card (V ι) : ℝ) * (if ∑ i ∈ S, x i ∈ Y then 1 else 0) := by
        rw [← sum_boole, mul_sum]
    _ = ∑ x ∈ Fintype.piFinset (fun _ : Fin m => A), ∑ r, charSum Y r * ∏ i ∈ S, chi r (x i) :=
        sum_congr rfl fun x _ => key x
    _ = ∑ r, charSum Y r * ∑ x ∈ Fintype.piFinset (fun _ : Fin m => A), ∏ i ∈ S, chi r (x i) := by
        rw [sum_comm]
        simp_rw [mul_sum]
    _ = ∑ r, charSum Y r * charSum A r ^ S.card * (A.card : ℝ) ^ (m - S.card) := by
        simp_rw [hprod, mul_assoc]

/-- **Every tuple satisfies a short relation.** If `A` is `m`-arithmetically connected and `0 ∉ A`,
every `x : Fin m → A` has some `S` with `|S| ≥ 2` and `Σ_{i ∈ S} xᵢ ∈ {0} ∪ A`. -/
lemma exists_relation {A : Finset (V ι)} (h0 : (0 : V ι) ∉ A) {m : ℕ}
    (hAC : IsArithConnected m A) {x : Fin m → V ι} (hx : ∀ i, x i ∈ A) :
    ∃ S : Finset (Fin m), 2 ≤ S.card ∧ (∑ i ∈ S, x i = 0 ∨ ∑ i ∈ S, x i ∈ A) := by
  by_cases hdep : ∃ S : Finset (Fin m), S.Nonempty ∧ ∑ i ∈ S, x i = 0
  · obtain ⟨S, hSne, hS⟩ := hdep
    refine ⟨S, ?_, Or.inl hS⟩
    by_contra hlt
    obtain ⟨i, rfl⟩ := card_eq_one.1 (by have := hSne.card_pos; omega : S.card = 1)
    rw [sum_singleton] at hS
    exact h0 (hS ▸ hx i)
  have hdep' : ∀ S : Finset (Fin m), S.Nonempty → ∑ i ∈ S, x i ≠ 0 :=
    fun S hS h => hdep ⟨S, hS, h⟩
  have hinj : Function.Injective x := by
    intro i j hij
    by_contra hne
    exact hdep' {i, j} (insert_nonempty _ _) (by rw [sum_pair hne, hij, add_self_V])
  have hpull : ∀ S' ⊆ univ.image x, (univ.filter fun i => x i ∈ S').image x = S' := by
    intro S' hS'
    ext y
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hy
      obtain ⟨i, -, rfl⟩ := mem_image.1 (hS' hy)
      exact ⟨i, hy, rfl⟩
  have hsum : ∀ S' ⊆ univ.image x,
      ∑ y ∈ S', y = ∑ i ∈ univ.filter (fun i => x i ∈ S'), x i := by
    intro S' hS'
    conv_lhs => rw [← hpull S' hS']
    exact sum_image fun i _ j _ h => hinj h
  have hcard : ∀ S' ⊆ univ.image x, (univ.filter fun i => x i ∈ S').card = S'.card := by
    intro S' hS'
    conv_rhs => rw [← hpull S' hS']
    exact (card_image_of_injective _ hinj).symm
  have hT : univ.image x ⊆ A := fun y hy => by
    obtain ⟨i, -, rfl⟩ := mem_image.1 hy
    exact hx i
  have hTcard : (univ.image x).card = m := by
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  have hind : IndepF2 (univ.image x) := by
    intro S' hS' hne
    rw [hsum S' hS']
    refine hdep' _ ?_
    rw [← card_pos, hcard S' hS']
    exact hne.card_pos
  obtain ⟨a, haA, haT, haspan⟩ := (hAC _ hT hTcard).resolve_left (not_not.2 hind)
  obtain ⟨S', hS', hS'a⟩ := mem_spanSub.1 haspan
  refine ⟨univ.filter fun i => x i ∈ S', ?_, Or.inr ?_⟩
  · rw [hcard S' hS']
    by_contra hlt
    rcases (by omega : S'.card = 0 ∨ S'.card = 1) with h | h
    · rw [card_eq_zero] at h
      subst h
      rw [sum_empty] at hS'a
      exact h0 (hS'a ▸ haA)
    · obtain ⟨b, rfl⟩ := card_eq_one.1 h
      rw [sum_singleton] at hS'a
      exact haT (hS'a ▸ hS' (mem_singleton_self b))
  · rw [← hsum S' hS', hS'a]
    exact haA

/-- **Green–Sanders, Lemma 5.3, first step**: an `m`-arithmetically connected `A` with `0 ∉ A` and
`|A| ≥ 2^{m+1}` has additive energy at least `|A|³ / (2^{m+1})²`. -/
theorem energy_of_arithConnected {A : Finset (V ι)} (h0 : (0 : V ι) ∉ A) {m : ℕ}
    (hAC : IsArithConnected m A) (hA : (2 : ℝ) ^ (m + 1) ≤ A.card) :
    (A.card : ℝ) ^ 3 ≤ ((2 : ℝ) ^ (m + 1)) ^ 2 * ∑ d, (repr2 A d : ℝ) ^ 2 := by
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : Finset (Fin m → V ι), Ω = Fintype.piFinset fun _ => A := ⟨_, rfl⟩
  obtain ⟨𝒮, h𝒮⟩ : ∃ 𝒮 : Finset (Finset (Fin m)), 𝒮 = univ.filter fun S => 2 ≤ S.card :=
    ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ∑ r, |charSum A r| ^ 3 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (Fintype.card (V ι) : ℝ) := ⟨_, rfl⟩
  have hNpos : 0 < N := hN ▸ cardV_pos
  have hApos : (0 : ℝ) < A.card := lt_of_lt_of_le (by positivity) hA
  have hM0 : 0 ≤ M := by rw [hM]; exact sum_nonneg fun r _ => by positivity
  have hS2 : ∀ S ∈ 𝒮, 2 ≤ S.card := fun S hS => by
    rw [h𝒮] at hS
    exact (mem_filter.1 hS).2
  have hSm : ∀ S : Finset (Fin m), S.card ≤ m := fun S => by
    simpa using card_le_univ S
  -- every tuple satisfies a relation
  have hcover : Ω ⊆ 𝒮.biUnion fun S => Ω.filter (fun x => ∑ i ∈ S, x i ∈ ({0} : Finset (V ι)))
      ∪ Ω.filter (fun x => ∑ i ∈ S, x i ∈ A) := by
    intro x hx
    have hxA : ∀ i, x i ∈ A := fun i => by
      rw [hΩ] at hx
      exact Fintype.mem_piFinset.1 hx i
    obtain ⟨S, hS, hrel⟩ := exists_relation h0 hAC hxA
    refine mem_biUnion.2 ⟨S, by rw [h𝒮]; exact mem_filter.2 ⟨mem_univ _, hS⟩, ?_⟩
    rcases hrel with h | h
    · exact mem_union_left _ (mem_filter.2 ⟨hx, by rw [h]; exact mem_singleton_self 0⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨hx, h⟩)
  have hΩcard : (Ω.card : ℝ) = (A.card : ℝ) ^ m := by
    rw [hΩ, Fintype.card_piFinset_const]
    push_cast
    rfl
  -- the relations `Σ_S x = 0`
  have hbound0 : ∀ S ∈ 𝒮, N * A.card ^ 2 *
      ((Ω.filter fun x => ∑ i ∈ S, x i ∈ ({0} : Finset (V ι))).card : ℝ) ≤
      N * A.card ^ (m + 1) := by
    intro S hS
    have hc0 : ∀ r, charSum ({0} : Finset (V ι)) r = 1 := fun r => by
      rw [charSum, sum_singleton, chi_zero_right]
    have hexp : S.card - 2 + (m - S.card) = m - 2 := by have := hS2 S hS; have := hSm S; omega
    have hexp' : (A.card : ℝ) * (A.card : ℝ) ^ (m - 2) * (A.card : ℝ) ^ 2 =
        (A.card : ℝ) ^ (m + 1) := by
      rw [← pow_succ', ← pow_add]
      congr 1
      have := hS2 S hS
      have := hSm S
      omega
    calc N * A.card ^ 2 * ((Ω.filter fun x => ∑ i ∈ S, x i ∈ ({0} : Finset (V ι))).card : ℝ)
        = (∑ r, charSum A r ^ S.card * (A.card : ℝ) ^ (m - S.card)) * A.card ^ 2 := by
          rw [mul_comm (N : ℝ), mul_assoc, hN, hΩ, card_sum_mem_eq]
          simp only [hc0, one_mul]
          ring
      _ ≤ (∑ r, charSum A r ^ 2 * (A.card : ℝ) ^ (m - 2)) * A.card ^ 2 := by
          refine mul_le_mul_of_nonneg_right (sum_le_sum fun r _ => ?_) (by positivity)
          have h := pow_mul_pow_le_of_abs_le (abs_charSum_le A r) (k := 2) (s := S.card)
            (t := m - S.card) (hS2 S hS)
          rwa [sq_abs, hexp] at h
      _ = N * A.card ^ (m + 1) := by
          rw [← sum_mul, sum_charSum_sq, ← hN, ← hexp']
          ring
  -- the relations `Σ_S x ∈ A`
  have hboundA : ∀ S ∈ 𝒮, N * A.card ^ 2 *
      ((Ω.filter fun x => ∑ i ∈ S, x i ∈ A).card : ℝ) ≤ A.card ^ m * M := by
    intro S hS
    have hexp : S.card + 1 - 3 + (m - S.card) = m - 2 := by
      have := hS2 S hS; have := hSm S; omega
    have hexp' : (A.card : ℝ) ^ (m - 2) * (A.card : ℝ) ^ 2 = (A.card : ℝ) ^ m := by
      rw [← pow_add]
      congr 1
      have := hS2 S hS
      have := hSm S
      omega
    calc N * A.card ^ 2 * ((Ω.filter fun x => ∑ i ∈ S, x i ∈ A).card : ℝ)
        = (∑ r, charSum A r ^ (S.card + 1) * (A.card : ℝ) ^ (m - S.card)) * A.card ^ 2 := by
          rw [mul_comm (N : ℝ), mul_assoc, hN, hΩ, card_sum_mem_eq, mul_sum, sum_mul]
          refine sum_congr rfl fun r _ => ?_
          ring
      _ ≤ (∑ r, |charSum A r| ^ 3 * (A.card : ℝ) ^ (m - 2)) * A.card ^ 2 := by
          refine mul_le_mul_of_nonneg_right (sum_le_sum fun r _ => ?_) (by positivity)
          have h := pow_mul_pow_le_of_abs_le (abs_charSum_le A r) (k := 3) (s := S.card + 1)
            (t := m - S.card) (by have := hS2 S hS; omega)
          rwa [hexp] at h
      _ = A.card ^ m * M := by
          rw [← sum_mul, ← hM, mul_assoc, hexp']
          ring
  -- summing over `S`
  have hsum : N * A.card ^ 2 * (A.card : ℝ) ^ m ≤
      2 ^ m * (N * A.card ^ (m + 1) + A.card ^ m * M) := by
    have h1 : (Ω.card : ℝ) ≤ ∑ S ∈ 𝒮,
        (((Ω.filter fun x => ∑ i ∈ S, x i ∈ ({0} : Finset (V ι))).card : ℝ) +
          ((Ω.filter fun x => ∑ i ∈ S, x i ∈ A).card : ℝ)) := by
      have h := (card_le_card hcover).trans card_biUnion_le
      have h' : ∑ S ∈ 𝒮, ((Ω.filter fun x => ∑ i ∈ S, x i ∈ ({0} : Finset (V ι))) ∪
          Ω.filter (fun x => ∑ i ∈ S, x i ∈ A)).card ≤ ∑ S ∈ 𝒮,
          ((Ω.filter fun x => ∑ i ∈ S, x i ∈ ({0} : Finset (V ι))).card +
            (Ω.filter fun x => ∑ i ∈ S, x i ∈ A).card) :=
        sum_le_sum fun S _ => card_union_le _ _
      exact_mod_cast h.trans h'
    have h𝒮card : (𝒮.card : ℝ) ≤ 2 ^ m := by
      have h : 𝒮.card ≤ 2 ^ m := by
        rw [h𝒮]
        exact (card_filter_le _ _).trans (by rw [card_univ, Fintype.card_finset, Fintype.card_fin])
      exact_mod_cast h
    calc N * A.card ^ 2 * (A.card : ℝ) ^ m = N * A.card ^ 2 * Ω.card := by rw [hΩcard]
      _ ≤ N * A.card ^ 2 * ∑ S ∈ 𝒮,
          (((Ω.filter fun x => ∑ i ∈ S, x i ∈ ({0} : Finset (V ι))).card : ℝ) +
            ((Ω.filter fun x => ∑ i ∈ S, x i ∈ A).card : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ∑ S ∈ 𝒮, (N * A.card ^ 2 *
            ((Ω.filter fun x => ∑ i ∈ S, x i ∈ ({0} : Finset (V ι))).card : ℝ) +
          N * A.card ^ 2 * ((Ω.filter fun x => ∑ i ∈ S, x i ∈ A).card : ℝ)) := by
          rw [mul_sum]
          exact sum_congr rfl fun S _ => by ring
      _ ≤ ∑ _S ∈ 𝒮, (N * A.card ^ (m + 1) + A.card ^ m * M) :=
          sum_le_sum fun S hS => add_le_add (hbound0 S hS) (hboundA S hS)
      _ = 𝒮.card * (N * A.card ^ (m + 1) + A.card ^ m * M) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 2 ^ m * (N * A.card ^ (m + 1) + A.card ^ m * M) :=
          mul_le_mul_of_nonneg_right h𝒮card (by positivity)
  -- `M ≥ N |A|² / 2^{m+1}`
  have hM_low : N * A.card ^ 2 ≤ 2 ^ (m + 1) * M := by
    have h1 : (A.card : ℝ) ^ m * (N * A.card ^ 2) ≤
        (A.card : ℝ) ^ m * (2 ^ m * (N * A.card) + 2 ^ m * M) := by
      calc (A.card : ℝ) ^ m * (N * A.card ^ 2) = N * A.card ^ 2 * (A.card : ℝ) ^ m := by ring
        _ ≤ 2 ^ m * (N * A.card ^ (m + 1) + A.card ^ m * M) := hsum
        _ = (A.card : ℝ) ^ m * (2 ^ m * (N * A.card) + 2 ^ m * M) := by ring
    have h2 := le_of_mul_le_mul_left h1 (by positivity)
    have h3 : 2 ^ m * (N * A.card) ≤ N * A.card ^ 2 / 2 := by
      have : (2 : ℝ) ^ m * 2 ≤ A.card := by rw [← pow_succ]; exact hA
      have hNA : 0 ≤ N * A.card := by positivity
      nlinarith
    have h4 : (2 : ℝ) ^ (m + 1) = 2 * 2 ^ m := by ring
    rw [h4]
    linarith
  -- Cauchy–Schwarz
  have hcs : M ^ 2 ≤ (∑ r, charSum A r ^ 2) * ∑ r, charSum A r ^ 4 := by
    have h := sum_mul_sq_le_sq_mul_sq univ (fun r => |charSum A r|) (fun r => charSum A r ^ 2)
    have e1 : ∀ r, |charSum A r| * charSum A r ^ 2 = |charSum A r| ^ 3 := fun r => by
      rw [← sq_abs (charSum A r)]
      ring
    have e2 : ∀ r, (charSum A r ^ 2) ^ 2 = charSum A r ^ 4 := fun r => by ring
    simp only [e1, sq_abs, e2] at h
    rw [hM]
    exact h
  rw [sum_charSum_sq, sum_charSum_pow_four, ← hN] at hcs
  -- conclusion
  have h5 : (N * A.card ^ 2) ^ 2 ≤ (2 ^ (m + 1) * M) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hM_low 2
  have h6 : N ^ 2 * A.card * (A.card : ℝ) ^ 3 ≤
      N ^ 2 * A.card * (((2 : ℝ) ^ (m + 1)) ^ 2 * ∑ d, (repr2 A d : ℝ) ^ 2) := by
    calc N ^ 2 * A.card * (A.card : ℝ) ^ 3 = (N * A.card ^ 2) ^ 2 := by ring
      _ ≤ (2 ^ (m + 1) * M) ^ 2 := h5
      _ = ((2 : ℝ) ^ (m + 1)) ^ 2 * M ^ 2 := by ring
      _ ≤ ((2 : ℝ) ^ (m + 1)) ^ 2 * (N * A.card * (N * ∑ d, (repr2 A d : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = N ^ 2 * A.card * (((2 : ℝ) ^ (m + 1)) ^ 2 * ∑ d, (repr2 A d : ℝ) ^ 2) := by ring
  exact le_of_mul_le_mul_left h6 (by positivity)

end MathProofs.Erdos86.Barriers.GreenSanders
