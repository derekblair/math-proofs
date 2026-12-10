import MathProofs.Erdos86.Barriers.QuadraticBias
import Mathlib.Data.Nat.Log

/-!
# PROOF.md Theorem 7: quadratic predicates

`quadratic_barrier : Theorem7_quadratic` and `quadratic_rate : Theorem7_quadraticRate` prove the
`Statements.lean` propositions as stated there. Fix `η > 0` and let
`r = ⌊log₂ (2η)^{-2}⌋ + 1` (`formsBound`). Call a direction heavy if it retains at least
`(1/2 + η) 2^{n-1}` edges (`heavyDirs`); then `ρ(G) ≤ 1/2 + η + |heavy|/n` for every `G ⊆ Q_n`
(`density_le_heavy`). A heavy quadratic direction is a Boolean function of at most `r` linear forms
(`exists_isRep_heavy`, by `QuadraticBias.exists_dirFun_of_quadratic`). If `G` is square-free,
fewer than `D_r` such directions are dense (`LinearForms.card_lt_of_isRep`), so
`ρ(G) ≤ 1/2 + η + D_r/n` (`density_le_of_quadratic`).

* Qualitative: let `n → ∞`, then `η → 0`.
* Rate: `2^r ≤ 1/(2η^2)` gives `D_r ≤ 2^{9 r 2^{4r}} ≤ 2^{9/(32 η^{10})}`
  (`denseBound_formsBound_le`). With `L = log n` and `η = L^{-1/10}`, this is `2^{9L/32} ≤ e^{L/2}`,
  so `D_r/n ≤ e^{-L/2} ≤ η` and `ρ(G) ≤ 1/2 + 2 (log n)^{-1/10}`.
-/

namespace MathProofs.Erdos86.Barriers

open Finset Filter

namespace QuadraticBarrier

open LinearForms QuadraticBias

variable {n : ℕ}

/-- Densities of cube subgraphs are at most `1`. -/
theorem density_le_one {G : Finset (Fin n × Finset (Fin n))} (hn : 0 < n)
    (hGc : G ⊆ cubeEdges n) : density G ≤ 1 := by
  have hD : (0 : ℝ) < n * 2 ^ (n - 1) := mul_pos (by exact_mod_cast hn) (by positivity)
  rw [density, div_le_one hD]
  have h := card_le_card hGc
  rw [card_cubeEdges] at h
  exact_mod_cast h

/-- A direction given by `r` linear forms is given by `r' ≥ r` linear forms. -/
theorem dirFunOfLinearForms_mono {G : Finset (Fin n × Finset (Fin n))} {i : Fin n} {r r' : ℕ}
    (h : DirFunOfLinearForms G r i) (hr : r ≤ r') : DirFunOfLinearForms G r' i := by
  obtain ⟨s, hs, L, g, hg⟩ := h
  exact ⟨s, hs.trans hr, L, g, hg⟩

/-- The number `⌊log₂ (2η)^{-2}⌋ + 1` of linear forms describing a quadratic direction of bias at
least `2η`. -/
noncomputable def formsBound (η : ℝ) : ℕ :=
  Nat.log 2 ⌊1 / (2 * η) ^ 2⌋₊ + 1

/-- If `2^d (2η)^2 ≤ 1`, then `d + 1 ≤ ⌊log₂ (2η)^{-2}⌋ + 1`. -/
theorem succ_le_formsBound {η : ℝ} (hη : 0 < η) {d : ℕ} (hd : (2 : ℝ) ^ d * (2 * η) ^ 2 ≤ 1) :
    d + 1 ≤ formsBound η := by
  have hpos : (0 : ℝ) < (2 * η) ^ 2 := by positivity
  have h1 : ((2 ^ d : ℕ) : ℝ) ≤ 1 / (2 * η) ^ 2 := by
    rw [le_div_iff₀ hpos]
    push_cast
    exact hd
  exact Nat.succ_le_succ (Nat.le_log_of_pow_le (by norm_num) (Nat.le_floor h1))

/-- For `0 < η ≤ 1/2`, `2^{formsBound η} ≤ 1/(2η^2)`. -/
theorem two_pow_formsBound_le {η : ℝ} (hη : 0 < η) (hη2 : η ≤ 1 / 2) :
    (2 : ℝ) ^ formsBound η ≤ 1 / (2 * η ^ 2) := by
  have hpos : (0 : ℝ) < (2 * η) ^ 2 := by positivity
  have hm1 : (1 : ℝ) ≤ 1 / (2 * η) ^ 2 := by
    rw [le_div_iff₀ hpos, one_mul]
    nlinarith
  have hm0 : ⌊1 / (2 * η) ^ 2⌋₊ ≠ 0 := (Nat.floor_pos.2 hm1).ne'
  have h1 : ((2 ^ Nat.log 2 ⌊1 / (2 * η) ^ 2⌋₊ : ℕ) : ℝ) ≤ 1 / (2 * η) ^ 2 :=
    le_trans (by exact_mod_cast Nat.pow_log_le_self 2 hm0) (Nat.floor_le (by positivity))
  push_cast at h1
  have hη0 : η ≠ 0 := hη.ne'
  rw [formsBound, pow_succ]
  calc (2 : ℝ) ^ Nat.log 2 ⌊1 / (2 * η) ^ 2⌋₊ * 2 ≤ 1 / (2 * η) ^ 2 * 2 := by linarith
    _ = 1 / (2 * η ^ 2) := by field_simp

/-- **Quantitative bound.** For `0 < η ≤ 1/2`, `D_r ≤ 2^{9/(32 η^{10})}` with `r = formsBound η`. -/
theorem denseBound_formsBound_le {η : ℝ} (hη : 0 < η) (hη2 : η ≤ 1 / 2) :
    (denseBound (formsBound η) : ℝ) ≤ (2 : ℝ) ^ (9 / (32 * η ^ 10)) := by
  obtain ⟨r, hr⟩ : ∃ r, r = formsBound η := ⟨_, rfl⟩
  rw [← hr]
  have h1 : denseBound r ≤ 2 ^ (9 * r * 2 ^ (4 * r)) :=
    denseBound_le r (by rw [hr, formsBound]; omega)
  have h2 : 9 * r * 2 ^ (4 * r) ≤ 9 * (2 ^ r) ^ 5 := by
    calc 9 * r * 2 ^ (4 * r) ≤ 9 * 2 ^ r * 2 ^ (4 * r) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le)
      _ = 9 * (2 ^ r) ^ 5 := by ring
  have h3 : ((9 * (2 ^ r) ^ 5 : ℕ) : ℝ) ≤ 9 / (32 * η ^ 10) := by
    have h := two_pow_formsBound_le hη hη2
    rw [← hr] at h
    have hη0 : η ≠ 0 := hη.ne'
    push_cast
    calc 9 * ((2 : ℝ) ^ r) ^ 5 ≤ 9 * (1 / (2 * η ^ 2)) ^ 5 := by gcongr
      _ = 9 / (32 * η ^ 10) := by
        field_simp
        ring
  calc (denseBound r : ℝ) ≤ ((2 ^ (9 * r * 2 ^ (4 * r)) : ℕ) : ℝ) := by exact_mod_cast h1
    _ = (2 : ℝ) ^ ((9 * r * 2 ^ (4 * r) : ℕ) : ℝ) := by
        rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ (2 : ℝ) ^ (9 / (32 * η ^ 10)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_trans (by exact_mod_cast h2) h3)

/-- The directions of `G` retaining at least `(1/2 + η) 2^{n-1}` edges. -/
noncomputable def heavyDirs (G : Finset (Fin n × Finset (Fin n))) (η : ℝ) : Finset (Fin n) :=
  univ.filter fun k => (1 / 2 + η) * 2 ^ (n - 1) ≤ (dirCount G k : ℝ)

/-- **Heavy directions.** For every `G ⊆ Q_n`, `ρ(G) ≤ 1/2 + η + |heavyDirs G η|/n`. -/
theorem density_le_heavy {G : Finset (Fin n × Finset (Fin n))} (hn : 0 < n)
    (hGc : G ⊆ cubeEdges n) {η : ℝ} (hη : 0 ≤ η) :
    density G ≤ 1 / 2 + η + ((heavyDirs G η).card : ℝ) / n := by
  classical
  have hP : (0 : ℝ) < 2 ^ (n - 1) := by positivity
  -- Count edges direction by direction.
  have hdir : ∀ k : Fin n, ((univ.filter fun x : Finset (Fin n) => (k, x) ∈ G).card : ℝ) ≤
      (if k ∈ heavyDirs G η then (2 : ℝ) ^ (n - 1) else 0) + (1 / 2 + η) * 2 ^ (n - 1) := by
    intro k
    split_ifs with hk
    · have hsub : (univ.filter fun x : Finset (Fin n) => (k, x) ∈ G) ⊆
          univ.filter fun x : Finset (Fin n) => k ∉ x := by
        intro x hx
        rw [mem_filter] at hx ⊢
        exact ⟨hx.1, mem_cubeEdges.1 (hGc hx.2)⟩
      have h1 := card_le_card hsub
      rw [card_filter_not_mem] at h1
      have h1' : ((univ.filter fun x : Finset (Fin n) => (k, x) ∈ G).card : ℝ) ≤ 2 ^ (n - 1) := by
        exact_mod_cast h1
      have : (0 : ℝ) ≤ (1 / 2 + η) * 2 ^ (n - 1) := by positivity
      linarith
    · rw [heavyDirs, mem_filter] at hk
      have : ¬ ((1 / 2 + η) * 2 ^ (n - 1) ≤ (dirCount G k : ℝ)) := fun h => hk ⟨mem_univ _, h⟩
      rw [dirCount] at this
      linarith [not_le.mp this]
  have hsum : (G.card : ℝ) ≤
      (heavyDirs G η).card * 2 ^ (n - 1) + n * ((1 / 2 + η) * 2 ^ (n - 1)) := by
    rw [card_eq_sum_dir G]
    push_cast
    calc ∑ k : Fin n, ((univ.filter fun x : Finset (Fin n) => (k, x) ∈ G).card : ℝ)
        ≤ ∑ k : Fin n, ((if k ∈ heavyDirs G η then (2 : ℝ) ^ (n - 1) else 0) +
            (1 / 2 + η) * 2 ^ (n - 1)) := sum_le_sum fun k _ => hdir k
      _ = (heavyDirs G η).card * 2 ^ (n - 1) + n * ((1 / 2 + η) * 2 ^ (n - 1)) := by
          rw [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, sum_const, card_univ,
            Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  rw [density, div_le_iff₀ (mul_pos hN hP)]
  have e : (1 / 2 + η + ((heavyDirs G η).card : ℝ) / n) * (n * 2 ^ (n - 1)) =
      n * ((1 / 2 + η) * 2 ^ (n - 1)) + ((heavyDirs G η).card : ℝ) * 2 ^ (n - 1) := by
    field_simp
  rw [e]
  linarith

/-- Heavy directions are dense. -/
theorem heavyDirs_subset {G : Finset (Fin n × Finset (Fin n))} (hn : 0 < n) {η : ℝ}
    (hη : 0 < η) : heavyDirs G η ⊆ denseDirs G := by
  intro k hk
  have hk' := (mem_filter.1 hk).2
  rw [dirCount] at hk'
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  have h2 : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  have hP : (0 : ℝ) < 2 ^ (n - 1) := by positivity
  have : (2 : ℝ) ^ n < 4 * ((univ.filter fun x : Finset (Fin n) => (k, x) ∈ G).card : ℝ) := by
    rw [h2]
    nlinarith
  exact_mod_cast this

/-- **Heavy quadratic directions.** The heavy directions of a quadratic `G ⊆ Q_n` have normal forms
with `formsBound η` linear forms. -/
theorem exists_isRep_heavy {G : Finset (Fin n × Finset (Fin n))} (hGc : G ⊆ cubeEdges n)
    (hquad : ∀ i, DirQuadratic G i) {η : ℝ} (hη : 0 < η) :
    ∃ (L : Fin n → Fin (formsBound η) → Fin n → ZMod 2)
      (g : Fin n → (Fin (formsBound η) → ZMod 2) → Bool),
      ∀ k ∈ heavyDirs G η, IsRep G k (L k) (g k) := by
  have hrep : ∀ k, ∃ (L : Fin (formsBound η) → Fin n → ZMod 2)
      (g : (Fin (formsBound η) → ZMod 2) → Bool), k ∈ heavyDirs G η → IsRep G k L g := by
    intro k
    by_cases hk : k ∈ heavyDirs G η
    · obtain ⟨d, hd, hdir⟩ := exists_dirFun_of_quadratic hGc (hquad k) hη (mem_filter.1 hk).2
      obtain ⟨L, g, h⟩ := exists_isRep (dirFunOfLinearForms_mono hdir (succ_le_formsBound hη hd))
      exact ⟨L, g, fun _ => h⟩
    · exact ⟨0, fun _ => false, fun h => absurd h hk⟩
  choose L g hLg using hrep
  exact ⟨L, g, hLg⟩

/-- **Quadratic predicates, fixed `η`.** If every direction of a square-free `G ⊆ Q_n` is given by
a quadratic predicate, then `ρ(G) ≤ 1/2 + η + D_r/n` with `r = formsBound η`. -/
theorem density_le_of_quadratic {G : Finset (Fin n × Finset (Fin n))} (hn : 0 < n)
    (hGc : G ⊆ cubeEdges n) (hsf : SquareFree G) (hquad : ∀ i, DirQuadratic G i) {η : ℝ}
    (hη : 0 < η) :
    density G ≤ 1 / 2 + η + (denseBound (formsBound η) : ℝ) / n := by
  obtain ⟨L, g, hLg⟩ := exists_isRep_heavy hGc hquad hη
  have hcard := card_lt_of_isRep hGc hsf (heavyDirs_subset hn hη) hLg
  have hcardR : ((heavyDirs G η).card : ℝ) ≤ (denseBound (formsBound η) : ℝ) := by
    exact_mod_cast hcard.le
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have h := density_le_heavy hn hGc hη.le
  have h' := div_le_div_of_nonneg_right hcardR hN.le
  linarith

end QuadraticBarrier

open QuadraticBarrier LinearForms

/-- **PROOF.md Theorem 7, quadratic predicates**: a sequence of square-free graphs defined by
quadratic Boolean predicates in each direction, with dimensions tending to infinity, has `limsup`
density at most `1/2`. -/
theorem quadratic_barrier : Theorem7_quadratic := by
  intro dim G hdim hG ε hε
  have hη : 0 < ε / 2 := by positivity
  filter_upwards [tendsto_atTop.1 hdim
    (⌈(denseBound (formsBound (ε / 2)) : ℝ) / (ε / 2)⌉₊ + 1)] with t ht
  have hn : 0 < dim t := by omega
  have hN : (0 : ℝ) < dim t := by exact_mod_cast hn
  have h1 := density_le_of_quadratic hn (hG t).1 (hG t).2.1 (hG t).2.2 hη
  have h2 : (denseBound (formsBound (ε / 2)) : ℝ) / dim t ≤ ε / 2 := by
    rw [div_le_iff₀ hN]
    have hc := Nat.le_ceil ((denseBound (formsBound (ε / 2)) : ℝ) / (ε / 2))
    have ht' : ((⌈(denseBound (formsBound (ε / 2)) : ℝ) / (ε / 2)⌉₊ : ℕ) : ℝ) + 1 ≤ dim t := by
      exact_mod_cast ht
    rw [div_le_iff₀ hη] at hc
    nlinarith
  linarith

/-- **PROOF.md Theorem 7, quadratic rate**: a square-free subgraph of `Q_n` defined by quadratic
Boolean predicates in each direction has density at most `1/2 + 2 (log n)^{-1/10}`. -/
theorem quadratic_rate : Theorem7_quadraticRate := by
  refine ⟨2, fun n G hn hGc hsf hquad => ?_⟩
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hL : 0 < Real.log n := Real.log_pos hn1
  obtain ⟨η, hηdef⟩ : ∃ η, η = Real.log n ^ (-(1 / 10 : ℝ)) := ⟨_, rfl⟩
  rw [← hηdef]
  have hη : 0 < η := hηdef ▸ Real.rpow_pos_of_pos hL _
  rcases le_or_gt (1 / 4) η with hbig | hsmall
  · have := density_le_one (by omega) hGc
    linarith
  · have h1 := density_le_of_quadratic (by omega) hGc hsf hquad hη
    have hD := denseBound_formsBound_le hη (by linarith)
    -- `η^{10} = 1/L`, so `D_r ≤ 2^{9L/32} ≤ e^{L/2}`.
    have hη10 : η ^ 10 = (Real.log n)⁻¹ := by
      rw [hηdef, ← Real.rpow_natCast, ← Real.rpow_mul hL.le,
        show (-(1 / 10 : ℝ)) * ((10 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    have hexp : (2 : ℝ) ^ (9 / (32 * η ^ 10)) ≤ Real.exp (Real.log n / 2) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), hη10, Real.exp_le_exp]
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      have e : 9 / (32 * (Real.log n)⁻¹) = 9 * Real.log n / 32 := by
        field_simp
      rw [e]
      nlinarith
    -- `e^{L/2} ≤ η n`, since `log L ≤ L - 1`.
    have hlogL := Real.log_le_sub_one_of_pos hL
    have hηn : Real.exp (Real.log n / 2) ≤ η * n := by
      have e : η * n = Real.exp (Real.log (Real.log n) * (-(1 / 10)) + Real.log n) := by
        rw [Real.exp_add, Real.exp_log (by linarith), hηdef, Real.rpow_def_of_pos hL]
      rw [e, Real.exp_le_exp]
      linarith
    have h2 : (denseBound (formsBound η) : ℝ) / n ≤ η := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith

end MathProofs.Erdos86.Barriers
