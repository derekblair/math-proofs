import MathProofs.NestedThreshold.Layout

/-!
# The capsule lower bound

Every admissible layout on at most `U` sites has at least `optimum C f U` capsule positions,
and needs at least `C + f` sites (`Layout.lower_bound`).

A domain is *high* if its threshold is at least `C`; a pair containing a high domain is
private automatically. For two low domains privacy forces `s i j + C ≤ k i + k j`
(`low_pair`). The lemmas `case_zero`, …, `case_four` derive, for `h = 0, …, 4` high domains,
exactly the five hypotheses of `Envelope.lower` from availability, the low-pair conditions and
occupancy; `case_zero` uses `parity_floor`. `Layout.lower_bound` splits on which of the four
domains are high and applies `lower`.
-/

namespace NestedThreshold

/-- Two low domains are private only if they share at most `k i + k j - C` sites. -/
theorem low_pair {C ki kj s : ℕ} (h : C ≤ ki + kj - min s (min ki kj)) (hi : ki < C)
    (hj : kj < C) : s + C ≤ ki + kj := by
  omega

/-- No high domain. -/
theorem case_zero {C f U M k0 k1 k2 k3 n0 n1 n2 n3 s01 s02 s03 s12 s13 s23 : ℕ}
    (hM : M = n0 + n1 + n2 + n3)
    (a0 : k0 + f ≤ n0) (a1 : k1 + f ≤ n1) (a2 : k2 + f ≤ n2) (a3 : k3 + f ≤ n3)
    (p01 : s01 + C ≤ k0 + k1) (p02 : s02 + C ≤ k0 + k2) (p03 : s03 + C ≤ k0 + k3)
    (p12 : s12 + C ≤ k1 + k2) (p13 : s13 + C ≤ k1 + k3) (p23 : s23 + C ≤ k2 + k3)
    (u01 : n0 + n1 ≤ s01 + U)
    (o1 : M ≤ s01 + s02 + s03 + s12 + s13 + s23 + U)
    (o2 : 2 * M ≤ s01 + s02 + s03 + s12 + s13 + s23 + 3 * U) :
    C+2*f ≤ U ∧ 2*C+C%2+4*f ≤ M ∧ 6*C+12*f ≤ 2*M+U ∧ 6*C+12*f ≤ M+3*U := by
  have floor := parity_floor C k0 k1 k2 k3 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  omega

/-- One high domain `d`; low domains `i`, `j`, `l`. -/
theorem case_one {C f U M kd ki kj kl nd ni nj nl sij sil sjl : ℕ}
    (hM : M = nd + ni + nj + nl) (hd : C ≤ kd)
    (ad : kd + f ≤ nd) (ai : ki + f ≤ ni) (aj : kj + f ≤ nj) (al : kl + f ≤ nl)
    (pij : sij + C ≤ ki + kj) (pil : sil + C ≤ ki + kl) (pjl : sjl + C ≤ kj + kl)
    (uij : ni + nj ≤ sij + U) (t : ni + nj + nl ≤ sij + sil + sjl + U) :
    C+2*f ≤ U ∧ 5*C+8*f ≤ 2*M ∧ 4*C+7*f ≤ M+U := by
  omega

/-- Two high domains `d`, `e`; low domains `i`, `j`. -/
theorem case_two {C f U M kd ke ki kj nd ne ni nj sij : ℕ}
    (hM : M = nd + ne + ni + nj) (hd : C ≤ kd) (he : C ≤ ke)
    (ad : kd + f ≤ nd) (ae : ke + f ≤ ne) (ai : ki + f ≤ ni) (aj : kj + f ≤ nj)
    (pij : sij + C ≤ ki + kj) (uij : ni + nj ≤ sij + U) :
    C+2*f ≤ U ∧ 3*C+4*f ≤ M := by
  omega

/-- Three high domains `d`, `e`, `g`; low domain `i`. -/
theorem case_three {C f U M kd ke kg ki nd ne ng ni : ℕ}
    (hM : M = nd + ne + ng + ni) (hd : C ≤ kd) (he : C ≤ ke) (hg : C ≤ kg) (hi : 0 < ki)
    (ad : kd + f ≤ nd) (ae : ke + f ≤ ne) (ag : kg + f ≤ ng) (ai : ki + f ≤ ni)
    (ud : nd ≤ U) :
    C+f ≤ U ∧ 3*C+1+4*f ≤ M := by
  omega

/-- Four high domains. -/
theorem case_four {C f U M k0 k1 k2 k3 n0 n1 n2 n3 : ℕ}
    (hM : M = n0 + n1 + n2 + n3)
    (h0 : C ≤ k0) (h1 : C ≤ k1) (h2 : C ≤ k2) (h3 : C ≤ k3)
    (a0 : k0 + f ≤ n0) (a1 : k1 + f ≤ n1) (a2 : k2 + f ≤ n2) (a3 : k3 + f ≤ n3)
    (u0 : n0 ≤ U) :
    C+f ≤ U ∧ 4*C+4*f ≤ M := by
  omega

theorem of_case_zero {C f U M : ℕ} (hC : 1 ≤ C) (hf : 2*f ≤ C)
    (h : C+2*f ≤ U ∧ 2*C+C%2+4*f ≤ M ∧ 6*C+12*f ≤ 2*M+U ∧ 6*C+12*f ≤ M+3*U) :
    C+f ≤ U ∧ optimum C f U ≤ M :=
  lower C f U M 0 hC hf (by decide) (fun _ => h) (fun h => absurd h (by decide))
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    (fun h => absurd h (by decide))

theorem of_case_one {C f U M : ℕ} (hC : 1 ≤ C) (hf : 2*f ≤ C)
    (h : C+2*f ≤ U ∧ 5*C+8*f ≤ 2*M ∧ 4*C+7*f ≤ M+U) :
    C+f ≤ U ∧ optimum C f U ≤ M :=
  lower C f U M 1 hC hf (by decide) (fun h => absurd h (by decide)) (fun _ => h)
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    (fun h => absurd h (by decide))

theorem of_case_two {C f U M : ℕ} (hC : 1 ≤ C) (hf : 2*f ≤ C)
    (h : C+2*f ≤ U ∧ 3*C+4*f ≤ M) :
    C+f ≤ U ∧ optimum C f U ≤ M :=
  lower C f U M 2 hC hf (by decide) (fun h => absurd h (by decide))
    (fun h => absurd h (by decide)) (fun _ => h) (fun h => absurd h (by decide))
    (fun h => absurd h (by decide))

theorem of_case_three {C f U M : ℕ} (hC : 1 ≤ C) (hf : 2*f ≤ C)
    (h : C+f ≤ U ∧ 3*C+1+4*f ≤ M) :
    C+f ≤ U ∧ optimum C f U ≤ M :=
  lower C f U M 3 hC hf (by decide) (fun h => absurd h (by decide))
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun _ => h)
    (fun h => absurd h (by decide))

theorem of_case_four {C f U M : ℕ} (hC : 1 ≤ C) (hf : 2*f ≤ C)
    (h : C+f ≤ U ∧ 4*C+4*f ≤ M) :
    C+f ≤ U ∧ optimum C f U ≤ M :=
  lower C f U M 4 hC hf (by decide) (fun h => absurd h (by decide))
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    (fun h => absurd h (by decide)) (fun _ => h)

namespace Layout

/-- **Lower bound.** An admissible layout on at most `U` sites uses at least `C + f` sites and
at least `optimum C f U` capsule positions. -/
theorem lower_bound {C f U : ℕ} (hC : 1 ≤ C) (hf : 2 * f ≤ C) {L : Layout}
    (hL : L.Admissible C f) (hU : L.sites ≤ U) :
    C + f ≤ U ∧ optimum C f U ≤ L.capsules := by
  obtain ⟨hk, ha, hp⟩ := hL
  -- occupancy, weakened to the cap `U`
  have hs := L.sites_eq
  have e0 := L.n_zero
  have e1 := L.n_one
  have e2 := L.n_two
  have e3 := L.n_three
  have e01 := L.s_zero_one
  have e02 := L.s_zero_two
  have e03 := L.s_zero_three
  have e12 := L.s_one_two
  have e13 := L.s_one_three
  have e23 := L.s_two_three
  have u0 : L.n 0 ≤ U := by omega
  have u1 : L.n 1 ≤ U := by omega
  have u2 : L.n 2 ≤ U := by omega
  have u3 : L.n 3 ≤ U := by omega
  have u01 : L.n 0 + L.n 1 ≤ L.s 0 1 + U := by omega
  have u02 : L.n 0 + L.n 2 ≤ L.s 0 2 + U := by omega
  have u03 : L.n 0 + L.n 3 ≤ L.s 0 3 + U := by omega
  have u12 : L.n 1 + L.n 2 ≤ L.s 1 2 + U := by omega
  have u13 : L.n 1 + L.n 3 ≤ L.s 1 3 + U := by omega
  have u23 : L.n 2 + L.n 3 ≤ L.s 2 3 + U := by omega
  have t012 : L.n 0 + L.n 1 + L.n 2 ≤ L.s 0 1 + L.s 0 2 + L.s 1 2 + U := by omega
  have t013 : L.n 0 + L.n 1 + L.n 3 ≤ L.s 0 1 + L.s 0 3 + L.s 1 3 + U := by omega
  have t023 : L.n 0 + L.n 2 + L.n 3 ≤ L.s 0 2 + L.s 0 3 + L.s 2 3 + U := by omega
  have t123 : L.n 1 + L.n 2 + L.n 3 ≤ L.s 1 2 + L.s 1 3 + L.s 2 3 + U := by omega
  obtain ⟨o1', o2', -⟩ := L.occupancy_sum
  have o1 : L.capsules ≤ L.s 0 1 + L.s 0 2 + L.s 0 3 + L.s 1 2 + L.s 1 3 + L.s 2 3 + U := by
    omega
  have o2 : 2 * L.capsules ≤
      L.s 0 1 + L.s 0 2 + L.s 0 3 + L.s 1 2 + L.s 1 3 + L.s 2 3 + 3 * U := by
    omega
  clear e0 e1 e2 e3 e01 e02 e03 e12 e13 e23 hs o1' o2'
  -- privacy of low pairs
  have q01 := fun h h' => low_pair (hp 0 1 (by decide)) h h'
  have q02 := fun h h' => low_pair (hp 0 2 (by decide)) h h'
  have q03 := fun h h' => low_pair (hp 0 3 (by decide)) h h'
  have q12 := fun h h' => low_pair (hp 1 2 (by decide)) h h'
  have q13 := fun h h' => low_pair (hp 1 3 (by decide)) h h'
  have q23 := fun h h' => low_pair (hp 2 3 (by decide)) h h'
  have hM := L.capsules_eq
  rcases Nat.lt_or_ge (L.k 0) C with h0 | h0 <;>
  rcases Nat.lt_or_ge (L.k 1) C with h1 | h1 <;>
  rcases Nat.lt_or_ge (L.k 2) C with h2 | h2 <;>
  rcases Nat.lt_or_ge (L.k 3) C with h3 | h3
  -- low low low low
  · exact of_case_zero hC hf (case_zero hM (ha 0) (ha 1) (ha 2) (ha 3) (q01 h0 h1) (q02 h0 h2)
      (q03 h0 h3) (q12 h1 h2) (q13 h1 h3) (q23 h2 h3) u01 o1 o2)
  -- low low low high
  · exact of_case_one hC hf (case_one (by rw [hM]; ring) h3 (ha 3) (ha 0) (ha 1) (ha 2)
      (q01 h0 h1) (q02 h0 h2) (q12 h1 h2) u01 t012)
  -- low low high low
  · exact of_case_one hC hf (case_one (by rw [hM]; ring) h2 (ha 2) (ha 0) (ha 1) (ha 3)
      (q01 h0 h1) (q03 h0 h3) (q13 h1 h3) u01 t013)
  -- low low high high
  · exact of_case_two hC hf (case_two (by rw [hM]; ring) h2 h3 (ha 2) (ha 3) (ha 0) (ha 1)
      (q01 h0 h1) u01)
  -- low high low low
  · exact of_case_one hC hf (case_one (by rw [hM]; ring) h1 (ha 1) (ha 0) (ha 2) (ha 3)
      (q02 h0 h2) (q03 h0 h3) (q23 h2 h3) u02 t023)
  -- low high low high
  · exact of_case_two hC hf (case_two (by rw [hM]; ring) h1 h3 (ha 1) (ha 3) (ha 0) (ha 2)
      (q02 h0 h2) u02)
  -- low high high low
  · exact of_case_two hC hf (case_two (by rw [hM]; ring) h1 h2 (ha 1) (ha 2) (ha 0) (ha 3)
      (q03 h0 h3) u03)
  -- low high high high
  · exact of_case_three hC hf (case_three (by rw [hM]; ring) h1 h2 h3 (hk 0) (ha 1) (ha 2)
      (ha 3) (ha 0) u1)
  -- high low low low
  · exact of_case_one hC hf (case_one hM h0 (ha 0) (ha 1) (ha 2) (ha 3) (q12 h1 h2)
      (q13 h1 h3) (q23 h2 h3) u12 t123)
  -- high low low high
  · exact of_case_two hC hf (case_two (by rw [hM]; ring) h0 h3 (ha 0) (ha 3) (ha 1) (ha 2)
      (q12 h1 h2) u12)
  -- high low high low
  · exact of_case_two hC hf (case_two (by rw [hM]; ring) h0 h2 (ha 0) (ha 2) (ha 1) (ha 3)
      (q13 h1 h3) u13)
  -- high low high high
  · exact of_case_three hC hf (case_three (by rw [hM]; ring) h0 h2 h3 (hk 1) (ha 0) (ha 2)
      (ha 3) (ha 1) u0)
  -- high high low low
  · exact of_case_two hC hf (case_two hM h0 h1 (ha 0) (ha 1) (ha 2) (ha 3) (q23 h2 h3) u23)
  -- high high low high
  · exact of_case_three hC hf (case_three (by rw [hM]; ring) h0 h1 h3 (hk 2) (ha 0) (ha 1)
      (ha 3) (ha 2) u0)
  -- high high high low
  · exact of_case_three hC hf (case_three hM h0 h1 h2 (hk 3) (ha 0) (ha 1) (ha 2) (ha 3) u0)
  -- high high high high
  · exact of_case_four hC hf (case_four hM h0 h1 h2 h3 (ha 0) (ha 1) (ha 2) (ha 3) u0)

end Layout

end NestedThreshold
