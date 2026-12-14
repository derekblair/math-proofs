import MathProofs.Erdos940.LocalLift
import MathProofs.Erdos940.FiniteFamily

open scoped BigOperators
open Finset

namespace Erdos940

/-- Small-prime Hensel lifting lower bound: if `p` is prime, `r ≥ 2`, `p.Coprime (d 0)`,
and `∑ j, d j ≡ a [MOD p^(2 v_p(r) + 1)]`, then for every `k ≥ 1`,
`solCount r d a (p^k) * p^(J_p * (r - 1)) ≥ p^(k * (r - 1))`. -/
theorem small_prime_solCount_lower {r p k a : ℕ} {d : Fin r → ℕ}
    (hr : 2 ≤ r) (hp : p.Prime) (hk : 1 ≤ k)
    (hd0 : p.Coprime (d ⟨0, by omega⟩))
    (hsum : (∑ j : Fin r, d j) ≡ a [MOD p ^ liftExp r p]) :
    p ^ (k * (r - 1)) ≤ solCount r d a (p ^ k) * p ^ (liftExp r p * (r - 1)) := by
  classical
  let J := liftExp r p
  have hJ_pos : 1 ≤ J := by unfold J liftExp; omega
  have hpk_pos : 0 < p ^ k := Nat.pow_pos hp.pos
  have hpJ_pos : 0 < p ^ J := Nat.pow_pos hp.pos
  by_cases hle : k ≤ J
  · -- Case k ≤ J: the all-ones vector is a solution modulo p^k
    let ones : Fin r → Fin (p ^ k) := fun _ => ⟨1 % p ^ k, Nat.mod_lt _ hpk_pos⟩
    have h1_lt : 1 < p ^ k := by
      have hp2 : 2 ≤ p := hp.two_le
      calc
        1 < 2 := by decide
        _ ≤ p := hp2
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
    have hones_mem : ones ∈ Finset.univ.filter (fun x : Fin r → Fin (p ^ k) =>
        (∑ j, d j * (x j).val ^ r) ≡ a [MOD p ^ k]) := by
      simp only [mem_filter, mem_univ, true_and]
      have hval : (∑ j, d j * (ones j).val ^ r) = ∑ j, d j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [ones, Nat.mod_eq_of_lt h1_lt]
      rw [hval]
      exact hsum.of_dvd (Nat.pow_dvd_pow p hle)
    have hsol_ge : 1 ≤ solCount r d a (p ^ k) :=
      Finset.card_pos.mpr ⟨ones, hones_mem⟩
    calc
      p ^ (k * (r - 1))
          ≤ p ^ (J * (r - 1)) := Nat.pow_le_pow_right hp.pos (Nat.mul_le_mul_right _ hle)
      _ = 1 * p ^ (J * (r - 1)) := (one_mul _).symm
      _ ≤ solCount r d a (p ^ k) * p ^ (J * (r - 1)) := Nat.mul_le_mul_right _ hsol_ge
  · -- Case k > J: lift each choice of the remaining r - 1 coordinates using LocalLift
    have hlt : J < k := Nat.lt_of_not_ge hle
    let b := k - J
    have hJb : J + b = k := by omega
    have hpb_pos : 0 < p ^ b := Nat.pow_pos hp.pos
    have hpow_mul : p ^ J * p ^ b = p ^ k := by rw [← pow_add, hJb]
    -- Factor r = p^e * u with p.Coprime u
    let e := r.factorization p
    let u := r / p ^ e
    have hpe_dvd : p ^ e ∣ r := Nat.ordProj_dvd r p
    have hr_eq : p ^ e * u = r := Nat.mul_div_cancel' hpe_dvd
    have hcop_u : p.Coprime u := by
      rw [Nat.Prime.coprime_iff_not_dvd hp]
      intro hpu
      have hpe1 : p ^ (e + 1) ∣ r := by
        rw [pow_succ, ← hr_eq]
        exact Nat.mul_dvd_mul_left (p ^ e) hpu
      have hle_fac : e + 1 ≤ r.factorization p :=
        (hp.pow_dvd_iff_le_factorization (by omega)).mp hpe1
      omega
    let j0 : Fin r := ⟨0, by omega⟩
    let d0 := d j0
    have hcop_d0u : p.Coprime (d0 * u) := hd0.mul_right hcop_u
    have hbij := LocalObstruction.normalized_binomial_permutation p e u d0 b hp.pos hcop_d0u
    -- For each tuple z : {j : Fin r // j ≠ j0} → Fin (p ^ b), build a valid solution x
    let tailCoord (z : {j : Fin r // j ≠ j0} → Fin (p ^ b)) (j : Fin r) (hj : j ≠ j0) : ℕ :=
      1 + p ^ J * (z ⟨j, hj⟩).val
    have htail_lt (z : {j : Fin r // j ≠ j0} → Fin (p ^ b)) (j : Fin r) (hj : j ≠ j0) :
        tailCoord z j hj < p ^ k := by
      have hpJ2 : 2 ≤ p ^ J := by
        calc
          2 ≤ p := hp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ J := Nat.pow_le_pow_right hp.pos hJ_pos
      have hz : (z ⟨j, hj⟩).val + 1 ≤ p ^ b := (z ⟨j, hj⟩).isLt
      have hmul : p ^ J * (z ⟨j, hj⟩).val + p ^ J ≤ p ^ J * p ^ b := by
        rw [← mul_add_one]
        exact Nat.mul_le_mul_left _ hz
      unfold tailCoord
      omega
    have hexists_x0 : ∀ z : {j : Fin r // j ≠ j0} → Fin (p ^ b),
        ∃ x0 : Fin (p ^ k),
          d0 * x0.val ^ r +
            ∑ j ∈ Finset.univ.erase j0,
              d j * (if hj : j ≠ j0 then tailCoord z j hj else 0) ^ r ≡ a [MOD p ^ k] := by
      intro z
      let S : ℕ := ∑ j ∈ Finset.univ.erase j0,
        d j * (if hj : j ≠ j0 then tailCoord z j hj else 0) ^ r
      have hS_mod : S ≡ ∑ j ∈ Finset.univ.erase j0, d j [MOD p ^ J] := by
        have hterm : ∀ j ∈ Finset.univ.erase j0,
            d j * (if hj : j ≠ j0 then tailCoord z j hj else 0) ^ r ≡ d j [MOD p ^ J] := by
          intro j hj
          have hne : j ≠ j0 := (mem_erase.mp hj).1
          have hval : (if hj : j ≠ j0 then tailCoord z j hj else 0) =
              1 + p ^ J * (z ⟨j, hne⟩).val := by
            simp [hne, tailCoord]
          rw [hval]
          have h1 : 1 + p ^ J * (z ⟨j, hne⟩).val ≡ 1 [MOD p ^ J] := by
            simp [Nat.ModEq, Nat.add_mul_mod_self_left]
          simpa using (h1.pow r).mul_left (d j)
        exact finset_sum_modEq _ hterm
      -- Target t = (a + p^k * S - S) ≡ a - S (mod p^k)
      -- More cleanly, pick target T < p^k such that T + S ≡ a [MOD p^k]
      let T : ℕ := (a + (p ^ k - S % p ^ k)) % p ^ k
      have hTS : T + S ≡ a [MOD p ^ k] := by
        have h1 : T ≡ a + (p ^ k - S % p ^ k) [MOD p ^ k] := Nat.mod_modEq _ _
        have h2 : T + S ≡ a + (p ^ k - S % p ^ k) + S % p ^ k [MOD p ^ k] :=
          h1.add (Nat.mod_modEq S (p ^ k)).symm
        have hltS : S % p ^ k < p ^ k := Nat.mod_lt _ hpk_pos
        have h3 : a + (p ^ k - S % p ^ k) + S % p ^ k = a + p ^ k := by omega
        rw [h3] at h2
        exact h2.trans (by simp [Nat.ModEq])
      have hTd0 : T ≡ d0 [MOD p ^ J] := by
        have h1 : T + S ≡ a [MOD p ^ J] := hTS.of_dvd (Nat.pow_dvd_pow p hlt.le)
        have h2 : d0 + ∑ j ∈ Finset.univ.erase j0, d j = ∑ j : Fin r, d j :=
          Finset.add_sum_erase _ _ (mem_univ j0)
        have h3 : d0 + S ≡ a [MOD p ^ J] := by
          have := (Nat.ModEq.refl d0).add hS_mod
          rw [h2] at this
          exact this.trans hsum
        exact Nat.ModEq.add_right_cancel' S (h1.trans h3.symm)
      -- Express T - d0 ≡ p^J * q (mod p^k) for some q < p^b
      let diff : ℕ := (T + (p ^ k - d0 % p ^ k)) % p ^ k
      have hdiff_d0 : d0 + diff ≡ T [MOD p ^ k] := by
        have h1 : diff ≡ T + (p ^ k - d0 % p ^ k) [MOD p ^ k] := Nat.mod_modEq _ _
        have h2 : d0 % p ^ k + diff ≡ d0 % p ^ k + (T + (p ^ k - d0 % p ^ k)) [MOD p ^ k] :=
          (Nat.ModEq.refl _).add h1
        have hltd0 : d0 % p ^ k < p ^ k := Nat.mod_lt _ hpk_pos
        have h3 : d0 % p ^ k + (T + (p ^ k - d0 % p ^ k)) = T + p ^ k := by omega
        rw [h3] at h2
        have h4 : d0 + diff ≡ d0 % p ^ k + diff [MOD p ^ k] :=
          (Nat.mod_modEq d0 (p ^ k)).symm.add_right _
        exact h4.trans (h2.trans (by simp [Nat.ModEq]))
      have hpJ_dvd_diff : p ^ J ∣ diff := by
        have h1 : d0 + diff ≡ d0 [MOD p ^ J] :=
          (hdiff_d0.of_dvd (Nat.pow_dvd_pow p hlt.le)).trans hTd0
        have h2 : diff ≡ 0 [MOD p ^ J] :=
          Nat.ModEq.add_left_cancel' d0 (by simpa using h1)
        exact Nat.modEq_zero_iff_dvd.mp h2
      let q : ℕ := diff / p ^ J
      have hq_eq : p ^ J * q = diff := Nat.mul_div_cancel' hpJ_dvd_diff
      obtain ⟨y, hy⟩ := hbij.2 ⟨q % p ^ b, Nat.mod_lt _ hpb_pos⟩
      have hy_mod : d0 * u * y.val + p * LocalObstruction.remTerm p e u d0 y.val ≡ q [MOD p ^ b] := by
        have hv : (d0 * u * y.val + p * LocalObstruction.remTerm p e u d0 y.val) % p ^ b = q % p ^ b :=
          congrArg Fin.val hy
        exact hv
      have hmul_mod : p ^ J * (d0 * u * y.val + p * LocalObstruction.remTerm p e u d0 y.val) ≡
          p ^ J * q [MOD p ^ k] := by
        rw [← hpow_mul]
        exact hy_mod.mul_left' (p ^ J)
      have hlift : d0 * (1 + p ^ (e + 1) * y.val) ^ r ≡ T [MOD p ^ k] := by
        rw [← hr_eq, LocalObstruction.binomial_first_lift]
        have h2e : 2 * e + 1 = J := rfl
        rw [h2e]
        have hstep1 : d0 + p ^ J * (d0 * u * y.val + p * LocalObstruction.remTerm p e u d0 y.val) ≡
            d0 + p ^ J * q [MOD p ^ k] := (Nat.ModEq.refl d0).add hmul_mod
        rw [hq_eq] at hstep1
        exact hstep1.trans hdiff_d0
      let x0 : Fin (p ^ k) := ⟨(1 + p ^ (e + 1) * y.val) % p ^ k, Nat.mod_lt _ hpk_pos⟩
      refine ⟨x0, ?_⟩
      have hx0_pow : d0 * x0.val ^ r ≡ d0 * (1 + p ^ (e + 1) * y.val) ^ r [MOD p ^ k] :=
        ((Nat.mod_modEq _ _).pow r).mul_left d0
      exact ((hx0_pow.trans hlift).add_right S).trans hTS
    -- Embed ({j // j ≠ j0} → Fin (p^b)) injectively into the solution set mod p^k
    let buildSol (z : {j : Fin r // j ≠ j0} → Fin (p ^ b)) : Fin r → Fin (p ^ k) :=
      fun j => if hj : j = j0 then Classical.choose (hexists_x0 z)
        else ⟨tailCoord z j hj, htail_lt z j hj⟩
    have hbuild_mem : ∀ z, buildSol z ∈ Finset.univ.filter (fun x : Fin r → Fin (p ^ k) =>
        (∑ j, d j * (x j).val ^ r) ≡ a [MOD p ^ k]) := by
      intro z
      simp only [mem_filter, mem_univ, true_and]
      rw [← Finset.add_sum_erase _ _ (mem_univ j0)]
      have h0 : d j0 * (buildSol z j0).val ^ r = d0 * (Classical.choose (hexists_x0 z)).val ^ r := by
        simp [buildSol, d0]
      have hrest : (∑ j ∈ Finset.univ.erase j0, d j * (buildSol z j).val ^ r) =
          ∑ j ∈ Finset.univ.erase j0,
            d j * (if hj : j ≠ j0 then tailCoord z j hj else 0) ^ r := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : j ≠ j0 := (mem_erase.mp hj).1
        simp [buildSol, hne]
      rw [h0, hrest]
      exact Classical.choose_spec (hexists_x0 z)
    have hbuild_inj : Function.Injective buildSol := by
      intro z1 z2 h
      funext ⟨j, hj⟩
      have hval : (buildSol z1 j).val = (buildSol z2 j).val := congrArg (fun f => (f j).val) h
      simp only [buildSol, hj, dite_false, tailCoord] at hval
      apply Fin.ext
      have hmul : p ^ J * (z1 ⟨j, hj⟩).val = p ^ J * (z2 ⟨j, hj⟩).val := by omega
      exact Nat.eq_of_mul_eq_mul_left hpJ_pos hmul
    have hcard_le : Fintype.card ({j : Fin r // j ≠ j0} → Fin (p ^ b)) ≤ solCount r d a (p ^ k) := by
      unfold solCount
      calc
        Fintype.card ({j : Fin r // j ≠ j0} → Fin (p ^ b))
            = (Finset.univ.image buildSol).card := by
              rw [Finset.card_image_of_injective _ hbuild_inj, Finset.card_univ]
        _ ≤ _ := Finset.card_le_card fun x hx => by
              obtain ⟨z, _, rfl⟩ := mem_image.mp hx
              exact hbuild_mem z
    have hdom_card : Fintype.card ({j : Fin r // j ≠ j0} → Fin (p ^ b)) =
        p ^ (b * (r - 1)) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl,
        Fintype.card_fin, Fintype.card_unique, ← pow_mul]
    rw [hdom_card] at hcard_le
    calc
      p ^ (k * (r - 1))
          = p ^ (b * (r - 1) + J * (r - 1)) := by
            congr 1; rw [← add_mul, show b + J = k by omega]
      _ = p ^ (b * (r - 1)) * p ^ (J * (r - 1)) := pow_add _ _ _
      _ ≤ solCount r d a (p ^ k) * p ^ (J * (r - 1)) := Nat.mul_le_mul_right _ hcard_le

end Erdos940
