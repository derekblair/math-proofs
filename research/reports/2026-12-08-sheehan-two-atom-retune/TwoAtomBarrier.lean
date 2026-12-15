import TwoAtomCert

/-!
# A two-atom barrier to uniform weight retuning at degree sixteen

The headline theorem of `paper.tex` (math-proofs PR #343, Theorem 1).

Take the 16-regular graph `G = C ∪ H` on 384 vertices with Hamilton cycle
`C`, as defined in `TwoAtomDefs.lean`. Let `ρ` be any root and let `α, β`
be real with `0 < 2β ≤ α < 1`. Then some atom `E ∈ ℬ_ρ` violates criterion
(2.3) of Liu–Liu–Ning: `Pr_p(E) (μ(E) + Φ(E)) > μ(E)`.

The statement here holds for every real `p`. The paper states it for
`p ∈ [0, 1]`, which is a special case.

Proof (paper, Sections 4 and 6):
1. Pick an intact block `j⁺` with `t ≡ ρ` and an intact block `j⁰` with
   `t ≢ ρ`. Lemma 2 (`pos_atom`) gives `E⁺`, and (2.3) for `E⁺` gives
   `p (1 + 15α¹⁵) ≤ β`. Lemma 3 (`zero_atom`) gives `E⁰`, and (2.3) for
   `E⁰` gives `(1 - p)¹⁵ P₀ ≤ α¹⁵`.
2. `key` (Proposition 4, root-free form) says
   `α¹⁵ < P₀ (1 - β/(1 + 15α¹⁵))¹⁵`, a contradiction.
-/

namespace TwoAtom

/-- **Theorem 1.** For every root `ρ` of the 384-vertex graph, every real
`α, β` with `0 < 2β ≤ α < 1` and every real `p`, some atom `E ∈ ℬ_ρ`
violates criterion (2.3): `μ(E) < Pr_p(E) (μ(E) + Φ(E))`. -/
theorem two_atom_barrier (ρ : ℕ) (hρ : ρ < 384) (α β p : ℝ) (hβ : 0 < 2 * β)
    (hαβ : 2 * β ≤ α) (hα : α < 1) :
    ∃ E ∈ family ρ, weight α β E < prob p E * (weight α β E + Phi ρ α β E) := by
  by_contra hcon
  have hcrit : Criterion ρ α β p := by
    intro E hE
    by_contra h
    exact hcon ⟨E, hE, lt_of_not_ge h⟩
  have hβ0 : 0 < β := by linarith
  have hα0 : 0 < α := by linarith
  -- intact blocks of both target parities
  obtain ⟨jp, hjp4, hjppar, hjpblk⟩ : ∃ j < 4, ρ % 2 = j % 2 ∧ ρ / 96 ≠ j := by
    by_cases h : ρ / 96 = ρ % 2
    · exact ⟨ρ % 2 + 2, by omega, by omega, by omega⟩
    · exact ⟨ρ % 2, by omega, by omega, h⟩
  obtain ⟨j0, hj04, hj0par, hj0blk⟩ : ∃ j < 4, ρ % 2 = 1 - j % 2 ∧ ρ / 96 ≠ j := by
    by_cases h : ρ / 96 = 1 - ρ % 2
    · exact ⟨3 - ρ % 2, by omega, by omega, by omega⟩
    · exact ⟨1 - ρ % 2, by omega, by omega, h⟩
  obtain ⟨Ep, hEp, hEp1, hEp2, hPhip⟩ := pos_atom hρ hjp4 hjppar hjpblk hα0.le hβ0.le
  obtain ⟨E0, hE0, hE01, hE02, hPhi0⟩ := zero_atom hρ hj04 hj0par hj0blk hα0.le hβ0.le
  have hp1 := hcrit Ep hEp
  have hp2 := hcrit E0 hE0
  simp only [prob, weight, hEp1, hEp2, hE01, hE02, pow_zero, one_mul, mul_one] at hp1 hp2
  set s : ℝ := 1 + 15 * α ^ 15 with hs
  have hspos : 0 < s := by positivity
  -- Lemma 2: `p ≤ β / s`
  have hpb : p ≤ β / s := by
    by_contra h
    rw [not_le] at h
    have hq : 0 < β / s := by positivity
    have h11 : (β / s) ^ 11 < p ^ 11 := pow_lt_pow_left₀ h hq.le (by norm_num)
    have hp11 : 0 ≤ p ^ 11 := pow_nonneg (hq.le.trans h.le) 11
    have hPhi : s ^ 11 ≤ β ^ 11 + Phi ρ α β Ep := by
      have : 0 ≤ β ^ 11 := by positivity
      linarith
    have : β ^ 11 < p ^ 11 * (β ^ 11 + Phi ρ α β Ep) := by
      calc β ^ 11 = (β / s) ^ 11 * s ^ 11 := by rw [div_pow]; field_simp
        _ < p ^ 11 * s ^ 11 := mul_lt_mul_of_pos_right h11 (by positivity)
        _ ≤ p ^ 11 * (β ^ 11 + Phi ρ α β Ep) := mul_le_mul_of_nonneg_left hPhi hp11
    linarith
  -- Lemma 3 and Proposition 4
  have hk := key (j0 % 2) hβ0 hαβ hα
  have hq1 : β / s < 1 := by
    rw [div_lt_one hspos]
    have : 0 ≤ α ^ 15 := by positivity
    linarith
  have h1p : 0 ≤ 1 - β / s := by linarith
  have hpow : (1 - β / s) ^ 15 ≤ (1 - p) ^ 15 := pow_le_pow_left₀ h1p (by linarith) 15
  have hP0 : 0 ≤ P0 (rowsOf (j0 % 2)) α β := le_trans zero_le_one (one_le_P0 _ hα0.le hβ0.le)
  have hlow : P0 (rowsOf (j0 % 2)) α β * (1 - β / s) ^ 15 ≤ (1 - p) ^ 15 * Phi ρ α β E0 := by
    rw [mul_comm]
    exact mul_le_mul hpow hPhi0 hP0 (pow_nonneg (h1p.trans (by linarith)) 15)
  have hα15 : 0 ≤ (1 - p) ^ 15 * α ^ 15 :=
    mul_nonneg (pow_nonneg (h1p.trans (by linarith)) 15) (by positivity)
  linarith

/-- Equivalently: criterion (2.3) fails for every root. -/
theorem not_criterion (ρ : ℕ) (hρ : ρ < 384) (α β p : ℝ) (hβ : 0 < 2 * β)
    (hαβ : 2 * β ≤ α) (hα : α < 1) : ¬ Criterion ρ α β p := by
  intro h
  obtain ⟨E, hE, hlt⟩ := two_atom_barrier ρ hρ α β p hβ hαβ hα
  exact absurd (h E hE) (not_le.mpr hlt)

end TwoAtom

#print axioms TwoAtom.two_atom_barrier
#print axioms TwoAtom.not_criterion
#print axioms TwoAtom.green_symm
#print axioms TwoAtom.green_irrefl
#print axioms TwoAtom.green_degree
#print axioms TwoAtom.green_not_red
