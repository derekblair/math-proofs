import MathProofs.Erdos366.Full

/-!
# Exact testing of the lower member

A residual with all its prime factors above `B` cannot contain five of
them, counted with multiplicity, when it is at most `B^5`. A nonsquare
2-full residual must therefore be the cube of a single prime.

We prove that the small-prime wheel, the primorial gcd test and repeated
gcd stripping reduce the original test to this residual criterion.
-/

namespace Erdos366

theorem full_mul_iff {k s r : ℕ} (hc : s.Coprime r) :
    Full k (s * r) ↔ Full k s ∧ Full k r := by
  constructor
  · intro h
    constructor
    · intro p hp hd
      exact ((hc.of_dvd_left hd).pow_left k).dvd_of_dvd_mul_right
        (h p hp (dvd_mul_of_dvd_left hd _))
    · intro p hp hd
      exact ((hc.symm.of_dvd_left hd).pow_left k).dvd_of_dvd_mul_left
        (h p hp (dvd_mul_of_dvd_right hd _))
  · rintro ⟨hs, hr⟩ p hp hd
    rcases hp.dvd_mul.mp hd with h | h
    · exact dvd_mul_of_dvd_left (hs p hp h) _
    · exact dvd_mul_of_dvd_right (hr p hp h) _

/-- Among positive numbers at most `B^5` with all prime factors above
`B`, 2-fullness is exactly the square-or-cube test. -/
theorem residual_iff {B n : ℕ} (hn : 0 < n) (hb : n ≤ B ^ 5)
    (hr : ∀ p : ℕ, p.Prime → p ∣ n → B < p) :
    Full 2 n ↔ IsSquare n ∨ ∃ x : ℕ, n = x ^ 3 := by
  constructor
  · intro hf
    by_cases hs : IsSquare n
    · exact .inl hs
    right
    rw [Nat.isSquare_iff_even_factorization] at hs
    push Not at hs
    obtain ⟨p, hp, ho⟩ := hs
    rw [Nat.even_iff] at ho
    have hd : p ∣ n := (hp.dvd_iff_one_le_factorization hn.ne').mpr (by omega)
    have hbp := hr p hp hd
    have h₂ := (hp.pow_dvd_iff_le_factorization hn.ne').mp (hf p hp hd)
    have h₅ : ¬p ^ 5 ∣ n := fun h =>
      (Nat.pow_lt_pow_left hbp (by decide : 5 ≠ 0)).not_ge ((Nat.le_of_dvd hn h).trans hb)
    rw [hp.pow_dvd_iff_le_factorization hn.ne'] at h₅
    have he : n.factorization p = 3 := by omega
    have h₃ : p ^ 3 ∣ n := (hp.pow_dvd_iff_le_factorization hn.ne').mpr he.ge
    obtain ⟨r, hrn⟩ := h₃
    refine ⟨p, ?_⟩
    suffices r = 1 by rw [hrn, this, mul_one]
    by_contra hr1
    obtain ⟨q, hq, hdq⟩ := Nat.exists_prime_and_dvd hr1
    have hqn : q ∣ n := hrn.symm ▸ dvd_mul_of_dvd_right hdq (p ^ 3)
    have hne : p ≠ q := by
      rintro rfl
      have h₄ : p ^ 4 ∣ n := by rw [hrn, pow_succ]; exact mul_dvd_mul dvd_rfl hdq
      have := (hp.pow_dvd_iff_le_factorization hn.ne').mp h₄
      omega
    have hc := (((Nat.coprime_primes hp hq).mpr hne).pow_left 3).pow_right 2
    have hd' := hc.mul_dvd_of_dvd_of_dvd ⟨r, hrn⟩ (hf q hq hqn)
    have hlt : B ^ 5 < p ^ 3 * q ^ 2 := by
      rw [show 5 = 3 + 2 from rfl, pow_add]
      exact Nat.mul_lt_mul_of_lt_of_lt (Nat.pow_lt_pow_left hbp (by decide))
        (Nat.pow_lt_pow_left (hr q hq hqn) (by decide))
    exact hlt.not_ge ((Nat.le_of_dvd hn hd').trans hb)
  · rintro (⟨x, rfl⟩ | ⟨x, rfl⟩) p hp hd
    · rw [← pow_two] at hd ⊢
      exact pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hd) _
    · exact (pow_dvd_pow p (by decide : 2 ≤ 3)).trans
        (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hd) _)

/-- The exact interval of primes used in the primorial test. -/
def primeRange (L B : ℕ) := (Finset.Ioc L B).filter Nat.Prime

def primeProduct (L B : ℕ) := ∏ p ∈ primeRange L B, p

theorem primeProduct_squarefree (L B : ℕ) : Squarefree (primeProduct L B) := by
  have pr (p) (h : p ∈ primeRange L B) : Nat.Prime p := (Finset.mem_filter.mp h).2
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hne
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (pr _ hp) (pr _ hq)).mpr hne)
  · exact fun i hi => (pr i hi).squarefree

theorem dvd_primeProduct_iff {p L B : ℕ} (hp : p.Prime) :
    p ∣ primeProduct L B ↔ L < p ∧ p ≤ B := by
  have hprod : (primeProduct L B).primeFactors = primeRange L B :=
    Nat.primeFactors_prod fun _ h => (Finset.mem_filter.mp h).2
  have h := Nat.mem_primeFactors_of_ne_zero (p := p) (primeProduct_squarefree L B).ne_zero
  rw [hprod] at h
  simpa [primeRange, hp] using h.symm

/-- A remainder modulo any ancestor product reduces correctly at the leaf.
No coprimality between batch entries is needed. -/
theorem gcd_from_ancestor {n M : ℕ} (h : n ∣ M) (P : ℕ) :
    ((P % M) % n).gcd n = n.gcd P := by
  rw [Nat.mod_mod_of_dvd _ h, ← Nat.gcd_rec]

def detected (L B n : ℕ) := (primeProduct L B % n).gcd n

theorem dvd_detected_iff {L B n p : ℕ} (hp : p.Prime) :
    p ∣ detected L B n ↔ p ∣ n ∧ L < p ∧ p ≤ B := by
  rw [detected, ← Nat.gcd_rec, Nat.dvd_gcd_iff, dvd_primeProduct_iff hp]

/-- The square test on the gcd checks all valuations in the interval. -/
theorem detected_sq_dvd_iff {L B n : ℕ} (hn : 0 < n) :
    detected L B n ^ 2 ∣ n ↔
      ∀ p : ℕ, p.Prime → p ∣ n → L < p → p ≤ B → p ^ 2 ∣ n := by
  have hsq : Squarefree (detected L B n) := by
    rw [detected, ← Nat.gcd_rec]
    exact (primeProduct_squarefree L B).squarefree_of_dvd (Nat.gcd_dvd_right _ _)
  constructor
  · intro h p hp hpn hl hb
    exact (pow_dvd_pow_of_dvd ((dvd_detected_iff hp).mpr ⟨hpn, hl, hb⟩) _).trans h
  · intro h
    apply (Nat.factorization_prime_le_iff_dvd (pow_ne_zero _ hsq.ne_zero) hn.ne').mp
    intro p hp
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    by_cases hd : p ∣ detected L B n
    · obtain ⟨hpn, hl, hb⟩ := (dvd_detected_iff hp).mp hd
      rw [Nat.factorization_eq_one_of_squarefree hsq hp hd, mul_one]
      exact (hp.pow_dvd_iff_le_factorization hn.ne').mp (h p hp hpn hl hb)
    · simp [Nat.factorization_eq_zero_of_not_dvd hd]

/-- Remove gcds repeatedly until no prime of `P` remains. -/
def strip (P n : ℕ) : ℕ :=
  if _h : 0 < n ∧ 1 < n.gcd P then strip P (n / n.gcd P) else n
termination_by n
decreasing_by exact Nat.div_lt_self _h.1 _h.2

private theorem pow_dvd_div_iff {n d p k : ℕ} (hd : d ∣ n) (hp : p.Prime) (h : ¬p ∣ d) :
    p ^ k ∣ n / d ↔ p ^ k ∣ n := by
  rw [← ((hp.coprime_iff_not_dvd.mpr h).pow_left k).dvd_mul_right, Nat.div_mul_cancel hd]

/-- Stripping kills precisely the factors supported by `P` and preserves
each prime power away from `P`. -/
theorem strip_spec {P n : ℕ} (hn : 0 < n) :
    strip P n ∣ n ∧ ∀ p k : ℕ, p.Prime → k ≠ 0 →
      (p ^ k ∣ strip P n ↔ p ^ k ∣ n ∧ ¬p ∣ P) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [strip]
    split
    · next h =>
      have hd := Nat.gcd_dvd_left n P
      have hi := ih _ (Nat.div_lt_self hn h.2)
        (Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.gcd_pos_of_pos_left _ hn))
      refine ⟨hi.1.trans (Nat.div_dvd_of_dvd hd), fun p k hp hk => ?_⟩
      rw [hi.2 p k hp hk]
      exact and_congr_left fun h' =>
        pow_dvd_div_iff hd hp (fun h'' => h' (h''.trans (Nat.gcd_dvd_right n P)))
    · next h =>
      have hg : n.gcd P = 1 := by
        have hpos := Nat.gcd_pos_of_pos_left P hn
        omega
      refine ⟨dvd_rfl, fun p k hp hk => ?_⟩
      refine ⟨fun hd => ⟨hd, fun h' => hp.not_dvd_one ?_⟩, And.left⟩
      exact hg ▸ Nat.dvd_gcd ((dvd_pow_self p hk).trans hd) h'

/-- With a single prime, the gcd loop is ordinary repeated trial division. -/
theorem strip_prime_step {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    strip p n = if p ∣ n then strip p (n / p) else n := by
  rw [strip]
  by_cases hd : p ∣ n
  · simp [Nat.gcd_eq_right hd, hn, hp.one_lt, hd]
  · simp [((hp.coprime_iff_not_dvd).mpr hd).symm.gcd_eq_one, hd]

def wheelPrimes (L : ℕ) := (List.range (L + 1)).filter Nat.Prime

theorem wheelPrimes_97 :
    wheelPrimes 97 = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
      53, 59, 61, 67, 71, 73, 79, 83, 89, 97] := by decide

theorem mem_wheelPrimes {p L : ℕ} : p ∈ wheelPrimes L ↔ p ≤ L ∧ p.Prime := by
  simp [wheelPrimes]

/-- The wheel accepts zero residues modulo `p²` and residues prime to `p`. -/
def Wheel (L n : ℕ) : Prop :=
  ∀ p ∈ wheelPrimes L, n % (p * p) = 0 ∨ n % (p * p) % p ≠ 0

theorem wheel_iff {L n : ℕ} :
    Wheel L n ↔ ∀ p : ℕ, p.Prime → p ∣ n → p ≤ L → p ^ 2 ∣ n := by
  have test (p : ℕ) : (n % (p * p) = 0 ∨ n % (p * p) % p ≠ 0) ↔
      (p ∣ n → p ^ 2 ∣ n) := by
    rw [Nat.mod_mod_of_dvd n (dvd_mul_right p p), pow_two, Nat.dvd_iff_mod_eq_zero,
      Nat.dvd_iff_mod_eq_zero]
    tauto
  simp only [Wheel, mem_wheelPrimes, test]
  exact ⟨fun h p hp hd hl => h p ⟨hl, hp⟩ hd, fun h p hm hd => h p hm.2 hd hm.1⟩

def trialDivide (ps : List ℕ) (n : ℕ) := ps.foldl (fun m p => strip p m) n

theorem trialDivide_spec {ps : List ℕ} {n : ℕ} (hn : 0 < n)
    (hps : ∀ p ∈ ps, Nat.Prime p) :
    trialDivide ps n ∣ n ∧ ∀ p k : ℕ, p.Prime → k ≠ 0 →
      (p ^ k ∣ trialDivide ps n ↔ p ^ k ∣ n ∧ p ∉ ps) := by
  induction ps generalizing n with
  | nil => simp [trialDivide]
  | cons a ps ih =>
    have ha := hps a (by simp)
    have hs := strip_spec (P := a) hn
    have hi := ih (Nat.pos_of_dvd_of_pos hs.1 hn)
      (fun p h => hps p (List.mem_cons_of_mem _ h))
    change trialDivide ps (strip a n) ∣ n ∧ _
    refine ⟨hi.1.trans hs.1, fun p k hp hk => ?_⟩
    change p ^ k ∣ trialDivide ps (strip a n) ↔ _
    rw [hi.2 p k hp hk, hs.2 p k hp hk, ha.dvd_iff_eq hp.ne_one, eq_comm (a := a),
      List.mem_cons]
    tauto

/-- After the gcd square test succeeds, divide by its square, strip any
remaining factors of the gcd, then strip the wheel primes one by one. -/
def residual (L B n : ℕ) : ℕ :=
  let g := detected L B n
  trialDivide (wheelPrimes L) (strip g (n / g ^ 2))

theorem residual_spec {n L B : ℕ} (hn : 0 < n) (hsq : detected L B n ^ 2 ∣ n) :
    residual L B n ∣ n ∧ ∀ p k : ℕ, p.Prime → k ≠ 0 →
      (p ^ k ∣ residual L B n ↔ p ^ k ∣ n ∧ B < p ∧ L < p) := by
  have hs := strip_spec (P := detected L B n)
    (Nat.div_pos (Nat.le_of_dvd hn hsq) (Nat.pos_of_dvd_of_pos hsq hn))
  have ht := trialDivide_spec (ps := wheelPrimes L) (Nat.pos_of_dvd_of_pos hs.1
    (Nat.div_pos (Nat.le_of_dvd hn hsq) (Nat.pos_of_dvd_of_pos hsq hn)))
    (fun _ h => (mem_wheelPrimes.mp h).2)
  refine ⟨ht.1.trans (hs.1.trans (Nat.div_dvd_of_dvd hsq)), fun p k hp hk => ?_⟩
  have hd : (p ^ k ∣ n / detected L B n ^ 2 ∧ ¬p ∣ detected L B n) ↔
      (p ^ k ∣ n ∧ ¬p ∣ detected L B n) :=
    and_congr_left fun h => pow_dvd_div_iff hsq hp (fun h' => h (hp.dvd_of_dvd_pow h'))
  rw [residual, ht.2 p k hp hk, hs.2 p k hp hk, hd, dvd_detected_iff hp, mem_wheelPrimes]
  by_cases h : p ^ k ∣ n
  · have h' := (dvd_pow_self p hk).trans h
    simp only [h, h', hp, true_and, and_true]
    omega
  · simp [h]

/-- Exact criterion for a candidate, allowing any wheel bound and any
fifth-root cutoff. The division by the squared gcd is used only when
the divisibility test has succeeded. -/
theorem classifier_iff {B n : ℕ} (hn : 0 < n) (hb : n ≤ B ^ 5) (L : ℕ) :
    Full 2 n ↔ Wheel L n ∧ detected L B n ^ 2 ∣ n ∧
      (IsSquare (residual L B n) ∨ ∃ x : ℕ, residual L B n = x ^ 3) := by
  have gate (h : Full 2 n) : detected L B n ^ 2 ∣ n :=
    (detected_sq_dvd_iff hn).mpr fun p hp hd _ _ => h p hp hd
  by_cases hg : detected L B n ^ 2 ∣ n
  · obtain ⟨hd, pow_iff⟩ := residual_spec hn hg
    have div_iff (p : ℕ) (hp : p.Prime) :
        p ∣ residual L B n ↔ p ∣ n ∧ B < p ∧ L < p := by
      simpa only [pow_one] using pow_iff p 1 hp one_ne_zero
    have hr := residual_iff (Nat.pos_of_dvd_of_pos hd hn) ((Nat.le_of_dvd hn hd).trans hb)
      (fun p hp h => ((div_iff p hp).mp h).2.1)
    rw [wheel_iff, ← hr]
    constructor
    · intro h
      refine ⟨fun p hp h' _ => h p hp h', hg, fun p hp h' => ?_⟩
      obtain ⟨hpn, hbounds⟩ := (div_iff p hp).mp h'
      exact (pow_iff p 2 hp (by decide)).mpr ⟨h p hp hpn, hbounds⟩
    · rintro ⟨hw, hsq, hf⟩ p hp hpn
      rcases le_or_gt p L with h | h
      · exact hw p hp hpn h
      rcases le_or_gt p B with h' | h'
      · exact (detected_sq_dvd_iff hn).mp hsq p hp hpn h h'
      · exact (hf p hp ((div_iff p hp).mpr ⟨hpn, h', h⟩)).trans hd
  · exact ⟨fun h => (hg (gate h)).elim, fun h => (hg h.2.1).elim⟩

/-- The fifth-root cutoff used for the sweep through `10^27` works for
both orientations, including the upper endpoint of the reverse control. -/
theorem classifier_10pow27 {n : ℕ} (hn : 0 < n) (hb : n ≤ 10 ^ 27 + 1) :
    Full 2 n ↔ Wheel 97 n ∧ detected 97 251189 n ^ 2 ∣ n ∧
      (IsSquare (residual 97 251189 n) ∨ ∃ x : ℕ, residual 97 251189 n = x ^ 3) :=
  classifier_iff hn (hb.trans (by decide : 10 ^ 27 + 1 ≤ 251189 ^ 5)) 97

end Erdos366
