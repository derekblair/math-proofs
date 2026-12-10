import MathProofs.Erdos86.Barriers.QuadraticBias

/-!
# PROOF.md Theorem 7: quadratic predicates

`quadratic_barrier : Theorem7_quadratic` proves the `Statements.lean` proposition as stated there.
Fix `η > 0` and let `r = ⌊(2η)^{-2}⌋`. A quadratic direction retaining at least
`(1/2 + η) 2^{n-1}` edges is a Boolean function of at most `r` linear forms
(`QuadraticBias.exists_dirFun_of_quadratic`). Fewer than `D_r` such directions are dense
(`LinearForms.card_lt_of_isRep`); the others retain fewer than `(1/2 + η) 2^{n-1}` edges each. So
`ρ(G) ≤ 1/2 + η + D_r/n` (`density_le_of_quadratic`). Let `n → ∞`, then `η → 0`.
-/

namespace MathProofs.Erdos86.Barriers

open Finset Filter

namespace QuadraticBarrier

open LinearForms QuadraticBias

variable {n : ℕ}

/-- A direction given by `r` linear forms is given by `r' ≥ r` linear forms. -/
theorem dirFunOfLinearForms_mono {G : Finset (Fin n × Finset (Fin n))} {i : Fin n} {r r' : ℕ}
    (h : DirFunOfLinearForms G r i) (hr : r ≤ r') : DirFunOfLinearForms G r' i := by
  obtain ⟨s, hs, L, g, hg⟩ := h
  exact ⟨s, hs.trans hr, L, g, hg⟩

/-- If `2^d (2η)^2 ≤ 1`, then `d + 1 ≤ ⌊(2η)^{-2}⌋`. -/
theorem succ_le_floor {η : ℝ} (hη : 0 < η) {d : ℕ} (hd : (2 : ℝ) ^ d * (2 * η) ^ 2 ≤ 1) :
    d + 1 ≤ ⌊1 / (2 * η) ^ 2⌋₊ := by
  have hpos : (0 : ℝ) < (2 * η) ^ 2 := by positivity
  have h1 : ((2 ^ d : ℕ) : ℝ) ≤ 1 / (2 * η) ^ 2 := by
    rw [le_div_iff₀ hpos]
    push_cast
    exact hd
  exact Nat.succ_le_of_lt (Nat.lt_two_pow_self.trans_le (Nat.le_floor h1))

/-- **Quadratic predicates, fixed `η`.** If every direction of a square-free `G ⊆ Q_n` is given by
a quadratic predicate, then `ρ(G) ≤ 1/2 + η + D_r/n` with `r = ⌊(2η)^{-2}⌋`. -/
theorem density_le_of_quadratic {G : Finset (Fin n × Finset (Fin n))} (hn : 0 < n)
    (hGc : G ⊆ cubeEdges n) (hsf : SquareFree G) (hquad : ∀ i, DirQuadratic G i) {η : ℝ}
    (hη : 0 < η) :
    density G ≤ 1 / 2 + η + (denseBound ⌊1 / (2 * η) ^ 2⌋₊ : ℝ) / n := by
  classical
  -- The directions retaining at least `(1/2 + η) 2^{n-1}` edges.
  set S := univ.filter fun k : Fin n => (1 / 2 + η) * 2 ^ (n - 1) ≤
    ((univ.filter fun x : Finset (Fin n) => (k, x) ∈ G).card : ℝ) with hS
  have hrep : ∀ k, ∃ (L : Fin ⌊1 / (2 * η) ^ 2⌋₊ → Fin n → ZMod 2)
      (g : (Fin ⌊1 / (2 * η) ^ 2⌋₊ → ZMod 2) → Bool), k ∈ S → IsRep G k L g := by
    intro k
    by_cases hk : k ∈ S
    · obtain ⟨d, hd, hdir⟩ := exists_dirFun_of_quadratic hGc (hquad k) hη (mem_filter.1 hk).2
      obtain ⟨L, g, h⟩ := exists_isRep (dirFunOfLinearForms_mono hdir (succ_le_floor hη hd))
      exact ⟨L, g, fun _ => h⟩
    · exact ⟨0, fun _ => false, fun h => absurd h hk⟩
  choose L g hLg using hrep
  have h2 : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  have hP : (0 : ℝ) < 2 ^ (n - 1) := by positivity
  have hSdense : S ⊆ denseDirs G := by
    intro k hk
    have hk' := (mem_filter.1 hk).2
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    have : (2 : ℝ) ^ n < 4 * ((univ.filter fun x : Finset (Fin n) => (k, x) ∈ G).card : ℝ) := by
      rw [h2]
      nlinarith
    exact_mod_cast this
  have hScard := card_lt_of_isRep hGc hsf hSdense fun k hk => hLg k hk
  -- Count edges direction by direction.
  have hdir : ∀ k : Fin n, ((univ.filter fun x : Finset (Fin n) => (k, x) ∈ G).card : ℝ) ≤
      (if k ∈ S then (2 : ℝ) ^ (n - 1) else 0) + (1 / 2 + η) * 2 ^ (n - 1) := by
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
    · rw [hS, mem_filter] at hk
      have : ¬ ((1 / 2 + η) * 2 ^ (n - 1) ≤
          ((univ.filter fun x : Finset (Fin n) => (k, x) ∈ G).card : ℝ)) :=
        fun h => hk ⟨mem_univ _, h⟩
      linarith [not_le.mp this]
  have hsum : (G.card : ℝ) ≤ S.card * 2 ^ (n - 1) + n * ((1 / 2 + η) * 2 ^ (n - 1)) := by
    rw [card_eq_sum_dir G]
    push_cast
    calc ∑ k : Fin n, ((univ.filter fun x : Finset (Fin n) => (k, x) ∈ G).card : ℝ)
        ≤ ∑ k : Fin n, ((if k ∈ S then (2 : ℝ) ^ (n - 1) else 0) + (1 / 2 + η) * 2 ^ (n - 1)) :=
          sum_le_sum fun k _ => hdir k
      _ = S.card * 2 ^ (n - 1) + n * ((1 / 2 + η) * 2 ^ (n - 1)) := by
          rw [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, sum_const, card_univ,
            Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hSD : (S.card : ℝ) ≤ (denseBound ⌊1 / (2 * η) ^ 2⌋₊ : ℝ) := by exact_mod_cast hScard.le
  rw [density, div_le_iff₀ (mul_pos hN hP)]
  have e : (1 / 2 + η + (denseBound ⌊1 / (2 * η) ^ 2⌋₊ : ℝ) / n) * (n * 2 ^ (n - 1)) =
      n * ((1 / 2 + η) * 2 ^ (n - 1)) + (denseBound ⌊1 / (2 * η) ^ 2⌋₊ : ℝ) * 2 ^ (n - 1) := by
    field_simp
  rw [e]
  nlinarith

end QuadraticBarrier

open QuadraticBarrier LinearForms in
/-- **PROOF.md Theorem 7, quadratic predicates**: a sequence of square-free graphs defined by
quadratic Boolean predicates in each direction, with dimensions tending to infinity, has `limsup`
density at most `1/2`. -/
theorem quadratic_barrier : Theorem7_quadratic := by
  intro dim G hdim hG ε hε
  have hη : 0 < ε / 2 := by positivity
  filter_upwards [tendsto_atTop.1 hdim
    (⌈(denseBound ⌊1 / (2 * (ε / 2)) ^ 2⌋₊ : ℝ) / (ε / 2)⌉₊ + 1)] with t ht
  have hn : 0 < dim t := by omega
  have hN : (0 : ℝ) < dim t := by exact_mod_cast hn
  have h1 := density_le_of_quadratic hn (hG t).1 (hG t).2.1 (hG t).2.2 hη
  have h2 : (denseBound ⌊1 / (2 * (ε / 2)) ^ 2⌋₊ : ℝ) / dim t ≤ ε / 2 := by
    rw [div_le_iff₀ hN]
    have hc := Nat.le_ceil ((denseBound ⌊1 / (2 * (ε / 2)) ^ 2⌋₊ : ℝ) / (ε / 2))
    have ht' : ((⌈(denseBound ⌊1 / (2 * (ε / 2)) ^ 2⌋₊ : ℝ) / (ε / 2)⌉₊ : ℕ) : ℝ) + 1 ≤ dim t := by
      exact_mod_cast ht
    rw [div_le_iff₀ hη] at hc
    nlinarith
  linarith

end MathProofs.Erdos86.Barriers
