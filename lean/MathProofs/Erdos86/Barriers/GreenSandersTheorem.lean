import MathProofs.Erdos86.Barriers.SubgroupConcentration

/-!
# The Green–Sanders theorem over `𝔽₂` (Green–Sanders, §6)

Section 6 of Green and Sanders, *Boolean functions with small spectral norm* (GAFA 18 (2008);
numbering of arXiv:math/0605524v2), on `V κ = 𝔽₂^κ`, from their Lemma 5.3, which enters as the
hypothesis `ArithConnectedConcentration` (proved in `ArithConcentration`).

* `CosetDetermined k F`: `F` is a function of membership in at most `k` cosets of subgroups.
* `cosetDetermined_of_invariant`: a function invariant under a subgroup `H` with `Σ |F| ≤ B |H|`
  is a function of membership in at most `B` cosets of `H`.
* `cosetBound_succ`: their Lemma 6.1 (the inductive step), in the form their proof of the main
  theorem uses it. An `ε`-almost integer-valued `f` with `‖f‖_A ≤ (t + 1)/2` and `f_ℤ ≠ 0` has a
  coset of a subgroup `H` on which its average is large (Proposition 5.1, `concentration`). With
  a spectral support `W ⊇ H^⊥` (Lemma 3.4, `exists_specSupp`), `f = ψ f + (f − ψ f)` with both
  parts almost integer-valued (Proposition 3.7, `almostInt_proj`), and `(ψ f)_ℤ ≠ 0`, so
  `‖ψ f‖_A ≥ 1/2`. Either both parts have `‖·‖_A ≤ t/2`, or `f − ψ f` rounds to `0` and
  `f_ℤ = (ψ f)_ℤ` is invariant under `W^⊥`, with at most `2^k / c` cosets of `W^⊥` in its
  support.
* `cosetBound`: by induction on `t`, the integer part `f_ℤ` of an `ε(t)`-almost integer-valued
  function with `‖f‖_A ≤ t/2` is determined by at most `k(t)` cosets.
* `greenSanders_boolean`: a `{0,1}`-valued function with `‖f‖_A ≤ M` is determined by at most
  `k(M)` cosets. Their Theorem 1.3 writes an integer-valued function of norm at most `M` as a
  signed sum of boundedly many coset indicators; only the coset determination is proved here.
-/

namespace MathProofs.Erdos86.Barriers.GreenSanders

open Finset

/-! ### Rounding -/

/-- A real number within `1/2` of an integer rounds to it. -/
lemma round_eq_of_abs_lt {x : ℝ} {n : ℤ} (h : |x - n| < 1 / 2) : round x = n := by
  rw [round_eq, Int.floor_eq_iff]
  have h' := abs_lt.1 h
  constructor <;> linarith [h'.1, h'.2]

/-- Rounding is additive on two numbers whose distances to the integers sum to less than `1/2`. -/
lemma round_add_of_near {a b : ℝ} (h : |a - round a| + |b - round b| < 1 / 2) :
    round (a + b) = round a + round b := by
  apply round_eq_of_abs_lt
  push_cast
  calc |a + b - (round a + round b)| = |(a - round a) + (b - round b)| := by congr 1; ring
    _ ≤ |a - round a| + |b - round b| := abs_add_le _ _
    _ < 1 / 2 := h

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### Functions determined by few cosets -/

/-- `C` is a coset `{x : x + y ∈ H}` of a subgroup `H`. -/
def IsCoset (C : Finset (V ι)) : Prop :=
  ∃ (H : Sub ι) (y : V ι), ∀ x, x ∈ C ↔ x + y ∈ H.carrier

/-- `F` is a function of membership in at most `k` cosets: points lying in the same cosets of a
family of at most `k` cosets have the same value. -/
def CosetDetermined {β : Type} (k : ℕ) (F : V ι → β) : Prop :=
  ∃ 𝒞 : Finset (Finset (V ι)), 𝒞.card ≤ k ∧ (∀ C ∈ 𝒞, IsCoset C) ∧
    ∀ x x', (∀ C ∈ 𝒞, x ∈ C ↔ x' ∈ C) → F x = F x'

namespace CosetDetermined

variable {β γ δ : Type}

/-- `CosetDetermined` is monotone in the number of cosets. -/
lemma mono {k k' : ℕ} {F : V ι → β} (h : CosetDetermined k F) (hk : k ≤ k') :
    CosetDetermined k' F := by
  obtain ⟨𝒞, h1, h2, h3⟩ := h
  exact ⟨𝒞, h1.trans hk, h2, h3⟩

/-- `CosetDetermined` respects pointwise equality. -/
lemma congr {k : ℕ} {F G : V ι → β} (h : CosetDetermined k F) (hFG : ∀ x, F x = G x) :
    CosetDetermined k G := by
  obtain ⟨𝒞, h1, h2, h3⟩ := h
  refine ⟨𝒞, h1, h2, fun x x' hx => ?_⟩
  rw [← hFG, ← hFG]
  exact h3 x x' hx

/-- A function of a coset-determined function is coset-determined. -/
lemma comp {k : ℕ} {F : V ι → β} (h : CosetDetermined k F) (g : β → γ) :
    CosetDetermined k (fun x => g (F x)) := by
  obtain ⟨𝒞, h1, h2, h3⟩ := h
  refine ⟨𝒞, h1, h2, fun x x' hx => ?_⟩
  show g (F x) = g (F x')
  rw [h3 x x' hx]

/-- Combining two coset-determined functions adds their numbers of cosets. -/
lemma map₂ {k₁ k₂ : ℕ} {F₁ : V ι → β} {F₂ : V ι → γ} (h₁ : CosetDetermined k₁ F₁)
    (h₂ : CosetDetermined k₂ F₂) (g : β → γ → δ) :
    CosetDetermined (k₁ + k₂) (fun x => g (F₁ x) (F₂ x)) := by
  obtain ⟨𝒞₁, h11, h12, h13⟩ := h₁
  obtain ⟨𝒞₂, h21, h22, h23⟩ := h₂
  refine ⟨𝒞₁ ∪ 𝒞₂, (card_union_le _ _).trans (add_le_add h11 h21), fun C hC => ?_,
    fun x x' hx => ?_⟩
  · rcases mem_union.1 hC with hC | hC
    · exact h12 C hC
    · exact h22 C hC
  · show g (F₁ x) (F₂ x) = g (F₁ x') (F₂ x')
    rw [h13 x x' fun C hC => hx C (mem_union_left _ hC),
      h23 x x' fun C hC => hx C (mem_union_right _ hC)]

end CosetDetermined

/-- A constant function needs no cosets. -/
lemma cosetDetermined_const {β : Type} (b : β) : CosetDetermined (ι := ι) 0 (fun _ => b) :=
  ⟨∅, by simp, by simp, fun _ _ _ => rfl⟩

/-- The coset `x + H`. -/
def cosetOf (H : Sub ι) (x : V ι) : Finset (V ι) := univ.filter fun z => z + x ∈ H.carrier

/-- Membership in the coset `x + H`. -/
lemma mem_cosetOf {H : Sub ι} {x z : V ι} : z ∈ cosetOf H x ↔ z + x ∈ H.carrier := by
  simp [cosetOf]

/-- A coset of `H` has `|H|` elements. -/
lemma card_cosetOf (H : Sub ι) (x : V ι) : (cosetOf H x).card = H.carrier.card := by
  refine card_nbij' (· + x) (· + x) (fun z hz => ?_) (fun h hh => ?_)
    (fun z _ => add_add_cancel_V z x) (fun h _ => add_add_cancel_V h x)
  · simpa [mem_cosetOf] using hz
  · simpa [mem_cosetOf, add_add_cancel_V] using hh

/-- **Counting cosets.** A function invariant under `H`, with `Σ |F| ≤ B |H|`, is a function of
membership in at most `B` cosets of `H`: those meeting its support. -/
theorem cosetDetermined_of_invariant (H : Sub ι) {F : V ι → ℤ}
    (hF : ∀ x, ∀ h ∈ H.carrier, F (x + h) = F x) {B : ℝ}
    (hB : ∑ x, |((F x : ℤ) : ℝ)| ≤ B * H.carrier.card) : CosetDetermined ⌊B⌋₊ F := by
  obtain ⟨S, hS⟩ : ∃ S : Finset (V ι), S = univ.filter fun x => F x ≠ 0 := ⟨_, rfl⟩
  have hmemS : ∀ x, x ∈ S ↔ F x ≠ 0 := fun x => by simp [hS]
  have hconst : ∀ x z, z ∈ cosetOf H x → F z = F x := by
    intro x z hz
    have h1 := hF x (z + x) (mem_cosetOf.1 hz)
    rwa [add_comm z x, ← add_assoc, add_self_V, zero_add] at h1
  have hself : ∀ x, x ∈ cosetOf H x := fun x => by
    rw [mem_cosetOf, add_self_V]
    exact H.zero_mem
  refine ⟨S.image (cosetOf H), ?_, ?_, ?_⟩
  · have hdisj : ((S.image (cosetOf H) : Finset (Finset (V ι))) :
        Set (Finset (V ι))).PairwiseDisjoint id := by
      intro C₁ hC₁ C₂ hC₂ hne
      obtain ⟨x₁, -, rfl⟩ := mem_image.1 (mem_coe.1 hC₁)
      obtain ⟨x₂, -, rfl⟩ := mem_image.1 (mem_coe.1 hC₂)
      refine disjoint_left.2 fun z hz1 hz2 => hne ?_
      have h12 : x₁ + x₂ ∈ H.carrier := by
        have h := H.add_mem _ (mem_cosetOf.1 hz1) _ (mem_cosetOf.1 hz2)
        rwa [add_add_add_comm, add_self_V, zero_add] at h
      ext w
      have e : w + x₁ + (x₁ + x₂) = w + x₂ := by
        rw [add_assoc, ← add_assoc x₁ x₁ x₂, add_self_V, zero_add]
      rw [mem_cosetOf, mem_cosetOf, ← H.add_mem_iff (x := w + x₁) h12, e]
    have hsub : (S.image (cosetOf H)).biUnion id ⊆ S := by
      intro z hz
      obtain ⟨C, hC, hzC⟩ := mem_biUnion.1 hz
      obtain ⟨x, hxS, rfl⟩ := mem_image.1 hC
      rw [hmemS, hconst x z hzC]
      exact (hmemS x).1 hxS
    have hcard1 : ((S.image (cosetOf H)).biUnion id).card =
        (S.image (cosetOf H)).card * H.carrier.card := by
      rw [card_biUnion hdisj]
      exact sum_const_nat fun C hC => by
        obtain ⟨x, -, rfl⟩ := mem_image.1 hC
        exact card_cosetOf H x
    have hSsum : (S.card : ℝ) ≤ ∑ x, |((F x : ℤ) : ℝ)| := by
      rw [card_eq_sum_ones, Nat.cast_sum]
      calc ∑ x ∈ S, ((1 : ℕ) : ℝ) ≤ ∑ x ∈ S, |((F x : ℤ) : ℝ)| := sum_le_sum fun x hx => by
            rw [Nat.cast_one, ← Int.cast_abs]
            exact_mod_cast Int.one_le_abs ((hmemS x).1 hx)
        _ ≤ ∑ x, |((F x : ℤ) : ℝ)| :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _
    have h1 : ((S.image (cosetOf H)).card : ℝ) * H.carrier.card ≤ B * H.carrier.card := by
      have h := card_le_card hsub
      rw [hcard1] at h
      have h2 : (((S.image (cosetOf H)).card * H.carrier.card : ℕ) : ℝ) ≤ S.card := by
        exact_mod_cast h
      push_cast at h2
      linarith
    have hHpos : (0 : ℝ) < H.carrier.card := by exact_mod_cast H.card_pos
    exact Nat.le_floor (le_of_mul_le_mul_right h1 hHpos)
  · intro C hC
    obtain ⟨x, -, rfl⟩ := mem_image.1 hC
    exact ⟨H, x, fun _ => mem_cosetOf⟩
  · intro x x' hx
    by_cases h0 : F x = 0
    · by_cases h0' : F x' = 0
      · rw [h0, h0']
      · have hx'S : x' ∈ S := (hmemS x').2 h0'
        exact hconst x' x ((hx _ (mem_image_of_mem _ hx'S)).2 (hself x'))
    · have hxS : x ∈ S := (hmemS x).2 h0
      exact (hconst x x' ((hx _ (mem_image_of_mem _ hxS)).1 (hself x))).symm

/-! ### The induction on the algebra norm -/

/-- **The statement proved by induction in Green–Sanders §6**: there are `ε > 0` and `k` such
that the integer part `f_ℤ = round ∘ f` of every `ε`-almost integer-valued `f` with
`‖f‖_A ≤ t/2` is a function of membership in at most `k` cosets. -/
def CosetBound (t : ℕ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ k : ℕ, ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (f : V κ → ℝ),
    anorm f ≤ (t : ℝ) / 2 → AlmostInt ε f → CosetDetermined k (fun x => round (f x))

/-- **The base case**: `‖f‖_A ≤ 0` forces `f = 0`, so `f_ℤ` is constant. -/
lemma cosetBound_zero : CosetBound 0 := by
  refine ⟨1, one_pos, 0, fun κ _ _ f hfM _ => ?_⟩
  have h0 : ∀ x, f x = 0 := fun x => by
    have h1 := abs_le_anorm f x
    have h2 : anorm f ≤ 0 := by simpa using hfM
    exact abs_nonpos_iff.1 (h1.trans h2)
  exact (cosetDetermined_const (0 : ℤ)).congr fun x => by
    show (0 : ℤ) = round (f x)
    rw [h0 x, round_zero]

/-- **The inductive step** (Green–Sanders, Lemma 6.1 and the proof of their main theorem), from
their Lemma 5.3: `CosetBound t` implies `CosetBound (t + 1)`. -/
theorem cosetBound_succ (hAC : ArithConnectedConcentration) {t : ℕ} (ht : CosetBound t) :
    CosetBound (t + 1) := by
  obtain ⟨εt, hεt, kt, hkt⟩ := ht
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ((t + 1 : ℕ) : ℝ) / 2 := ⟨_, rfl⟩
  have hMpos : 0 < M := by
    rw [hM]
    positivity
  have hMt : M = (t : ℝ) / 2 + 1 / 2 := by
    rw [hM]
    push_cast
    ring
  obtain ⟨ε₀, hε₀, c, hc, hconc⟩ := concentration hAC hMpos
  have hπ := piConst_pos hMpos.le
  -- the choice of `ε`
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℝ, m₀ = min (min ε₀ εt) (min c (1 / 8)) := ⟨_, rfl⟩
  have hm₀pos : 0 < m₀ := by
    rw [hm₀]
    exact lt_min (lt_min hε₀ hεt) (lt_min hc (by norm_num))
  have hm₀ε₀ : m₀ ≤ ε₀ := by
    rw [hm₀]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hm₀εt : m₀ ≤ εt := by
    rw [hm₀]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hm₀c : m₀ ≤ c := by
    rw [hm₀]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hm₀8 : m₀ ≤ 1 / 8 := by
    rw [hm₀]
    exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = m₀ / (2 * (1 + piConst M)) := ⟨_, rfl⟩
  have hεpos : 0 < ε := by
    rw [hε]
    positivity
  have hD : ε + piConst M * ε = m₀ / 2 := by
    rw [hε]
    field_simp
  have hπε0 : 0 ≤ piConst M * ε := (mul_pos hπ hεpos).le
  have hε12 : ε ≤ 1 / 2 := by linarith
  have hεε₀ : ε ≤ ε₀ := by linarith
  -- the number of frequencies adjoined by Lemma 3.4
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, k₀ = ⌊M / ε⌋₊ + 1 := ⟨_, rfl⟩
  have hk₀M : M < k₀ * ε := by
    have h1 : M / ε < k₀ := by
      rw [hk₀]
      push_cast
      exact Nat.lt_floor_add_one _
    rwa [div_lt_iff₀ hεpos] at h1
  refine ⟨ε, hεpos, max (kt + kt) ⌊2 ^ k₀ / c⌋₊, fun κ _ _ f hfM hf => ?_⟩
  have hfM' : anorm f ≤ M := by
    rw [hM]
    exact hfM
  by_cases hzero : ∀ x, round (f x) = 0
  · exact ((cosetDetermined_const (0 : ℤ)).congr fun x => (hzero x).symm).mono (Nat.zero_le _)
  obtain ⟨x1, hx1⟩ := not_forall.mp hzero
  -- Proposition 5.1
  obtain ⟨H, hHsum, x0, hx0⟩ := hconc κ f ε hfM' hεε₀ hf ⟨x1, hx1⟩
  -- Lemma 3.4, starting from `H^⊥`
  have hspec : anorm f - mass f (ann H).carrier < k₀ * ε := by
    have := mass_nonneg f (ann H).carrier
    linarith
  obtain ⟨W, hWsub, hWspec, hWcard⟩ := exists_specSupp f k₀ (ann H) hspec
  rw [ann_ann] at hWcard
  -- Proposition 3.7: both parts are almost integer-valued
  have hf1 : AlmostInt (piConst M * ε) (proj W f) :=
    almostInt_proj hMpos.le hfM' hε12 hεpos.le le_rfl hf hWspec
  have hf2 : AlmostInt (ε + piConst M * ε) (fun x => f x - proj W f x) :=
    almostInt_sub_proj hMpos.le hfM' hε12 hεpos.le le_rfl hf hWspec
  have hsplit := anorm_proj_add_anorm_sub W f
  have hround : ∀ x, round (f x) = round (proj W f x) + round (f x - proj W f x) := by
    intro x
    have h1 : |proj W f x - round (proj W f x)| ≤ piConst M * ε := hf1 x
    have h2 : |(f x - proj W f x) - round (f x - proj W f x)| ≤ ε + piConst M * ε := hf2 x
    have h := round_add_of_near (a := proj W f x) (b := f x - proj W f x) (by linarith)
    rw [show proj W f x + (f x - proj W f x) = f x by ring] at h
    exact h
  -- `(ψ f)_ℤ ≠ 0`, since `ψ_H (ψ f) = ψ_H f` has a large value
  have hpsi : proj (ann H) (proj W f) = proj (ann H) f := proj_proj hWsub f
  have hf1ne : ∃ y, round (proj W f y) ≠ 0 := by
    by_contra hcon
    have hsmall : ∀ y, |proj W f y| ≤ piConst M * ε := fun y => by
      have h1 : |proj W f y - round (proj W f y)| ≤ piConst M * ε := hf1 y
      have h0 : round (proj W f y) = 0 := by
        by_contra h
        exact hcon ⟨y, h⟩
      rwa [h0, Int.cast_zero, sub_zero] at h1
    have h2 := abs_proj_le (ann H) hsmall x0
    rw [hpsi] at h2
    linarith
  obtain ⟨y1, hy1⟩ := hf1ne
  have hf1big : 1 / 2 ≤ anorm (proj W f) := by
    have h1 : (1 : ℝ) ≤ |((round (proj W f y1) : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hy1
    have h2 : |proj W f y1 - round (proj W f y1)| ≤ piConst M * ε := hf1 y1
    have h3 := abs_le_anorm (proj W f) y1
    have h4 := abs_sub_abs_le_abs_sub ((round (proj W f y1) : ℤ) : ℝ) (proj W f y1)
    rw [abs_sub_comm] at h4
    linarith
  by_cases hbig : 1 / 2 ≤ anorm (fun x => f x - proj W f x)
  · -- both parts have algebra norm at most `t/2`
    have hA1 : anorm (proj W f) ≤ (t : ℝ) / 2 := by linarith
    have hA2 : anorm (fun x => f x - proj W f x) ≤ (t : ℝ) / 2 := by linarith
    have hC1 := hkt κ (proj W f) hA1 (hf1.mono (by linarith))
    have hC2 := hkt κ (fun x => f x - proj W f x) hA2 (hf2.mono (by linarith))
    exact ((hC1.map₂ hC2 (· + ·)).congr fun x => (hround x).symm).mono (le_max_left _ _)
  · -- `f − ψ f` rounds to `0`, so `f_ℤ = (ψ f)_ℤ` is invariant under `W^⊥`
    have hsmall2 : ∀ x, round (f x - proj W f x) = 0 := by
      intro x
      apply round_eq_of_abs_lt
      have h : |f x - proj W f x| ≤ anorm (fun x => f x - proj W f x) :=
        abs_le_anorm (fun x => f x - proj W f x) x
      rw [Int.cast_zero, sub_zero]
      linarith
    have hinv : ∀ x, ∀ h ∈ (ann W).carrier, round (f (x + h)) = round (f x) := by
      intro x h hh
      rw [hround, hround x, hsmall2, hsmall2, proj_add_of_mem_ann W f x hh]
    have hcount : ∑ x, |((round (f x) : ℤ) : ℝ)| ≤ 2 ^ k₀ / c * (ann W).carrier.card := by
      have h1 : (H.carrier.card : ℝ) ≤ 2 ^ k₀ * (ann W).carrier.card := by
        exact_mod_cast hWcard
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      calc (∑ x, |((round (f x) : ℤ) : ℝ)|) * c = c * ∑ x, |((round (f x) : ℤ) : ℝ)| :=
            mul_comm _ _
        _ ≤ H.carrier.card := hHsum
        _ ≤ 2 ^ k₀ * (ann W).carrier.card := h1
    exact (cosetDetermined_of_invariant (ann W) hinv hcount).mono (le_max_right _ _)

/-- **Green–Sanders, §6**, from their Lemma 5.3: `CosetBound t` for every `t`. -/
theorem cosetBound (hAC : ArithConnectedConcentration) : ∀ t : ℕ, CosetBound t
  | 0 => cosetBound_zero
  | t + 1 => cosetBound_succ hAC (cosetBound hAC t)

/-- **The Green–Sanders theorem for Boolean functions on `𝔽₂^κ`**, from their Lemma 5.3: for
every `M` there is `k(M)` such that every `{0,1}`-valued function of algebra norm at most `M` is a
function of membership in at most `k(M)` cosets. -/
theorem greenSanders_boolean (hAC : ArithConnectedConcentration) (M : ℝ) :
    ∃ k : ℕ, ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (f : V κ → ℝ),
      (∀ x, f x = 0 ∨ f x = 1) → anorm f ≤ M → CosetDetermined k f := by
  obtain ⟨ε, hε, k, hk⟩ := cosetBound hAC ⌈2 * M⌉₊
  refine ⟨k, fun κ _ _ f hf01 hfM => ?_⟩
  have hfM' : anorm f ≤ (⌈2 * M⌉₊ : ℝ) / 2 := by
    have := Nat.le_ceil (2 * M)
    linarith
  have hint : AlmostInt ε f := fun x => by
    rcases hf01 x with h | h <;> simp [h, hε.le]
  refine ((hk κ f hfM' hint).comp (fun z : ℤ => (z : ℝ))).congr fun x => ?_
  rcases hf01 x with h | h <;> simp [h]

end MathProofs.Erdos86.Barriers.GreenSanders
