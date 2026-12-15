import MathProofs.Erdos366.Local
import MathProofs.Erdos366.Normal
import MathProofs.Erdos366.Primes

/-!
# Counting the locally soluble coefficient pairs

The coefficient map is injective on the squarefree parameters, so sums over
triples give counts of pairs. Each accepted triple contributes one to the
total, and a locally soluble triple contributes a further `10 ^ 8`. The
whole search box has fewer than `10 ^ 8` entries.
-/

namespace Erdos366.Census

/-- A trial pass proposes the prime support. Its output is certified on the
entire squarefree input range by checking primality and the product. -/
def peel (x : ℕ) : List ℕ → List ℕ
  | [] => if x == 1 then [] else [x]
  | i :: l =>
    if x % i == 0 then i :: peel (x / i) l else peel x l

def support (n : ℕ) := peel n [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]

def isSqFree (n : ℕ) : Bool := primes2000 % n == 0

def isPrime (p : ℕ) : Bool :=
  if p ≤ 44 then decide p.Prime else p.gcd 13082761331670030 == 1

def supportOK (n : ℕ) : Bool :=
  !isSqFree n || ((support n).prod == n && (support n).all isPrime)

def allOK : ℕ → Bool
  | 0 => true
  | n + 1 => allOK n && supportOK (n + 1)

def accept (A B x d : ℕ) : Bool :=
  (A % 2 != 0 || B % 8 == 7) &&
  (A % 3 != 0 || B % 3 == 2) &&
  (B % 3 != 0 || A % 9 == 1 || A % 9 == 8) &&
  (support x).all (fun p => p < 5 || sqTest B p) &&
  (support d).all (fun p => p < 5 || cubeTest A p)

def packed (A x d : ℕ) : ℕ :=
  if x.gcd d == 1 && isSqFree d then if accept A (d ^ 3) x d then 100000001 else 1 else 0

def inner (A x : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => inner A x d + packed A x (d + 1)

def row (b c : ℕ) : ℕ :=
  let A := b ^ 4 * c ^ 5
  if A ≤ 10 ^ 9 && isSqFree (b * c) then inner A (b * c) 2000 else 0

def run (f : ℕ → ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => run f x k + f (x + (k + 1))

def cols (b : ℕ) : ℕ := run (row b) 0 63

def rows := run cols

private theorem isSqFree_iff {n : ℕ} (hn : n ≤ 2000) :
    isSqFree n = true ↔ Squarefree n := by
  rw [isSqFree, beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero, ← primorial_2000, squarefree_iff_dvd hn]

private theorem isPrime_sound {p : ℕ} (hp : p ≤ 2000) (ht : isPrime p = true) :
    p.Prime := by
  unfold isPrime at ht
  split at ht
  · exact of_decide_eq_true ht
  next h =>
    by_contra hnp
    have hm := Nat.minFac_prime (show p ≠ 1 by omega)
    have hmle : p.minFac ≤ 44 := by
      have hsq := Nat.minFac_sq_le_self (by omega : 0 < p) hnp
      by_contra! h
      have : 2025 ≤ p.minFac ^ 2 := Nat.pow_le_pow_left h 2
      omega
    have hd : p.minFac ∣ 13082761331670030 := by
      rw [← show primorial 44 = 13082761331670030 by decide +kernel, primorial_eq]
      exact (dvd_primeProduct_iff hm).mpr ⟨hm.pos, hmle⟩
    exact hm.not_dvd_one ((beq_iff_eq.mp ht) ▸ Nat.dvd_gcd (Nat.minFac_dvd p) hd)

private theorem allOK_spec {n k : ℕ} (h : allOK k = true) (hn : 0 < n) (hl : n ≤ k) :
    supportOK n = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [allOK, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hl with he | he
    · exact he.symm ▸ h.2
    · exact ih h.1 (by omega)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem verified : allOK 2000 = true := by decide +kernel

private theorem mem_support {n p : ℕ} (hn : n ≤ 2000) (hs : Squarefree n) :
    p ∈ support n ↔ p.Prime ∧ p ∣ n := by
  have hp := Nat.pos_of_ne_zero hs.ne_zero
  have h := allOK_spec verified hp hn
  simp only [supportOK, (isSqFree_iff hn).mpr hs, Bool.not_true, Bool.false_or,
    Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  have ht : ∀ q ∈ support n, Nat.Prime q := by
    intro q hq
    have hd : q ∣ n := h.1 ▸ List.dvd_prod hq
    exact isPrime_sound ((Nat.le_of_dvd hp hd).trans hn) (h.2 q hq)
  rw [(Nat.primeFactorsList_unique h.1 ht).mem_iff, Nat.mem_primeFactorsList hs.ne_zero]

private theorem accept_iff {b c d : ℕ} (hx : b * c ≤ 2000) (hd : d ≤ 2000)
    (hs : Squarefree (b * c)) (ht : Squarefree d) :
    accept (b ^ 4 * c ^ 5) (d ^ 3) (b * c) d = true ↔
      Everywhere (b ^ 4 * c ^ 5) (d ^ 3) := by
  have f (p : ℕ) (hp : p.Prime) : p ∣ b ^ 4 * c ^ 5 ↔ p ∣ b * c := by
    rw [hp.dvd_mul, hp.dvd_mul]
    exact or_congr
      ⟨hp.dvd_of_dvd_pow, fun h => dvd_pow h (by decide)⟩
      ⟨hp.dvd_of_dvd_pow, fun h => dvd_pow h (by decide)⟩
  have g (p : ℕ) (hp : p.Prime) : p ∣ d ^ 3 ↔ p ∣ d :=
    ⟨hp.dvd_of_dvd_pow, fun h => dvd_pow h (by decide)⟩
  rw [← local_iff_everywhere, Local]
  simp only [accept, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq,
    decide_eq_true_eq, List.all_eq_true, mem_support hx hs, mem_support hd ht]
  constructor
  · rintro ⟨⟨⟨⟨h₂, h₃⟩, h₉⟩, hsq⟩, hcu⟩
    refine ⟨fun h => h₂.resolve_left (not_not.mpr (Nat.mod_eq_zero_of_dvd h)),
      fun h => h₃.resolve_left (not_not.mpr (Nat.mod_eq_zero_of_dvd h)), ?_, ?_, ?_⟩
    · intro h
      rw [Nat.mod_eq_zero_of_dvd h] at h₉
      tauto
    · intro p hp h5 hx
      exact (hsq p ⟨hp, (f p hp).mp hx⟩).resolve_left (not_lt.mpr h5)
    · intro p hp h5 hd
      exact (hcu p ⟨hp, (g p hp).mp hd⟩).resolve_left (not_lt.mpr h5)
  · rintro ⟨h₂, h₃, h₉, hsq, hcu⟩
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · exact or_iff_not_imp_left.mpr fun h => h₂ (Nat.dvd_of_mod_eq_zero (not_not.mp h))
    · exact or_iff_not_imp_left.mpr fun h => h₃ (Nat.dvd_of_mod_eq_zero (not_not.mp h))
    · rw [or_assoc]
      exact or_iff_not_imp_left.mpr fun h => h₉ (Nat.dvd_of_mod_eq_zero (not_not.mp h))
    · rintro p ⟨hp, hd⟩
      exact or_iff_not_imp_left.mpr fun h => hsq p hp (not_lt.mp h) ((f p hp).mpr hd)
    · rintro p ⟨hp, hd⟩
      exact or_iff_not_imp_left.mpr fun h => hcu p hp (not_lt.mp h) ((g p hp).mpr hd)

open scoped Classical

private theorem bounds {b c : ℕ} (hb : 0 < b) (hc : 0 < c) (ha : b ^ 4 * c ^ 5 ≤ 10 ^ 9) :
    b * c ≤ 177 ∧ c ≤ 63 := by
  constructor
  · have hbc : (b * c) ^ 4 ≤ 10 ^ 9 := by
      rw [mul_pow]
      exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hc (by decide))) ha
    by_contra! h
    exact (by decide : ¬178 ^ 4 ≤ 10 ^ 9) ((Nat.pow_le_pow_left h 4).trans hbc)
  · have hc5 := (Nat.le_mul_of_pos_left (c ^ 5) (pow_pos hb 4)).trans ha
    by_contra! h
    exact (by decide : ¬64 ^ 5 ≤ 10 ^ 9) ((Nat.pow_le_pow_left h 5).trans hc5)

def grid : Finset (ℕ × ℕ × ℕ) :=
  Finset.Ioc 0 177 ×ˢ Finset.Ioc 0 63 ×ˢ Finset.Ioc 0 2000

def valid (t : ℕ × ℕ × ℕ) : Prop :=
  t.1 ^ 4 * t.2.1 ^ 5 ≤ 10 ^ 9 ∧ Squarefree (t.1 * t.2.1) ∧
    (t.1 * t.2.1).Coprime t.2.2 ∧ Squarefree t.2.2

noncomputable def triples := grid.filter valid

def coeff (t : ℕ × ℕ × ℕ) : ℕ × ℕ := (t.1 ^ 4 * t.2.1 ^ 5, t.2.2 ^ 3)

/-- The census counts pairs of coefficients, with no multiplicity. -/
noncomputable def pairs := triples.image coeff

noncomputable def soluble := pairs.filter (fun t => Everywhere t.1 t.2)

noncomputable def obstructed := pairs.filter (fun t => ¬ Everywhere t.1 t.2)

set_option maxRecDepth 8192 in
theorem mem_pairs {A B : ℕ} : (A, B) ∈ pairs ↔
    ∃ b c d : ℕ, Squarefree b ∧ Squarefree c ∧ Squarefree d ∧ b.Coprime c ∧
      b.Coprime d ∧ c.Coprime d ∧ A = b ^ 4 * c ^ 5 ∧ B = d ^ 3 ∧
      A ≤ 10 ^ 9 ∧ d ≤ 2000 := by
  constructor
  · intro h
    rw [pairs, Finset.mem_image] at h
    obtain ⟨⟨b, c, d⟩, ht, he⟩ := h
    rw [triples, Finset.mem_filter, grid, Finset.mem_product, Finset.mem_product] at ht
    obtain ⟨hg, ha, hs, hd, sd⟩ := ht
    obtain ⟨hbc, sb, sc⟩ := Nat.squarefree_mul_iff.mp hs
    obtain ⟨hbd, hcd⟩ := Nat.coprime_mul_iff_left.mp hd
    change (b ^ 4 * c ^ 5, d ^ 3) = (A, B) at he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨b, c, d, sb, sc, sd, hbc, hbd, hcd, rfl, rfl, ha, (Finset.mem_Ioc.mp hg.2.2).2⟩
  · intro h
    obtain ⟨b, c, d, sb, sc, sd, hbc, hbd, hcd, ha', hb', ha, hd⟩ := h
    subst A B
    have hb := Nat.pos_of_ne_zero sb.ne_zero
    have hc := Nat.pos_of_ne_zero sc.ne_zero
    have he := bounds hb hc ha
    rw [pairs, Finset.mem_image]
    refine ⟨(b, c, d), ?_, rfl⟩
    rw [triples, Finset.mem_filter, grid, Finset.mem_product, Finset.mem_product,
      Finset.mem_Ioc, Finset.mem_Ioc, Finset.mem_Ioc]
    exact ⟨⟨⟨hb, (Nat.le_mul_of_pos_right b hc).trans he.1⟩, ⟨hc, he.2⟩,
      Nat.pos_of_ne_zero sd.ne_zero, hd⟩, ha, Nat.squarefree_mul_iff.mpr ⟨hbc, sb, sc⟩,
      Nat.coprime_mul_iff_left.mpr ⟨hbd, hcd⟩, sd⟩

set_option maxRecDepth 8192 in
private theorem coeff_injective : Set.InjOn coeff (↑triples) := by
  intro t h t' h' he
  obtain ⟨b, c, d⟩ := t
  obtain ⟨e, f, g⟩ := t'
  simp only [Finset.mem_coe, triples, Finset.mem_filter, valid] at h h'
  have hs := h.2.2.1
  have hs' := h'.2.2.1
  obtain ⟨hbc, sb, sc⟩ := Nat.squarefree_mul_iff.mp hs
  obtain ⟨hef, se, sf⟩ := Nat.squarefree_mul_iff.mp hs'
  have h1 : b ^ 4 * c ^ 5 = e ^ 4 * f ^ 5 := congrArg Prod.fst he
  have h2 : d ^ 3 = g ^ 3 := congrArg Prod.snd he
  have hu := normal_three_unique (a := 1) (a' := 1) (by decide) sb sc hbc
    (by decide) se sf hef (by simpa using h1)
  have hd := Nat.pow_left_injective (by decide : 3 ≠ 0) h2
  exact Prod.ext hu.2.1 (Prod.ext hu.2.2 hd)

noncomputable def weight (t : ℕ × ℕ) : ℕ :=
  if Everywhere t.1 t.2 then 100000001 else 1

private theorem inner_sum (A x k : ℕ) :
    inner A x k = ∑ d ∈ Finset.Ioc 0 k, packed A x d := by
  induction k with
  | zero => simp [inner]
  | succ k ih => rw [inner, ih, Finset.sum_Ioc_succ_top (by omega)]

private theorem run_sum (f : ℕ → ℕ) (k : ℕ) :
    run f 0 k = ∑ i ∈ Finset.Ioc 0 k, f i := by
  induction k with
  | zero => simp [run]
  | succ k ih => rw [run, ih, zero_add, Finset.sum_Ioc_succ_top (by omega)]

private theorem row_spec {b c : ℕ} (hb : 0 < b) (hc : 0 < c) :
    row b c = ∑ d ∈ Finset.Ioc 0 2000,
      if valid (b, c, d) then weight (coeff (b, c, d)) else 0 := by
  by_cases ha : b ^ 4 * c ^ 5 ≤ 10 ^ 9
  · have hx : b * c ≤ 2000 := (bounds hb hc ha).1.trans (by decide)
    by_cases hs : Squarefree (b * c)
    · simp only [row, ha, decide_true, (isSqFree_iff hx).mpr hs, Bool.and_self, ite_true,
        inner_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdl := (Finset.mem_Ioc.mp hd).2
      simp only [packed, Bool.and_eq_true, beq_iff_eq, ← Nat.coprime_iff_gcd_eq_one,
        isSqFree_iff hdl, valid, ha, hs, true_and]
      by_cases ht : Squarefree d
      · by_cases he : Everywhere (b ^ 4 * c ^ 5) (d ^ 3)
        · simp only [weight, coeff, (accept_iff hx hdl hs ht).mpr he, he, ite_true]
        · have hn := mt (accept_iff hx hdl hs ht).mp he
          simp only [weight, coeff, hn, he, Bool.false_eq_true, ite_false]
      · simp [ht]
    · simp [row, valid, isSqFree_iff hx, hs]
  · simp only [row, valid, ha, decide_false, Bool.false_and, Bool.false_eq_true,
      false_and, ite_false, Finset.sum_const_zero]

set_option maxRecDepth 8192 in
/-- No integer search bound enters the exclusion of these pairs. -/
theorem no_solution_of_obstructed {A B : ℕ} (h : (A, B) ∈ obstructed) (u v : ℤ) :
    (A : ℤ) * v ^ 3 ≠ (B : ℤ) * u ^ 2 + 1 := by
  rw [obstructed, Finset.mem_filter] at h
  intro he
  apply h.2
  intro m _
  refine ⟨u, v, ?_⟩
  simpa only [Int.cast_mul, Int.cast_pow, Int.cast_add, Int.cast_natCast, Int.cast_one]
    using congrArg (Int.cast : ℤ → ZMod m) he

theorem rows_spec : rows 0 177 = pairs.card + 100000000 * soluble.card := by
  calc
    rows 0 177 = ∑ t ∈ triples, weight (coeff t) := by
      rw [rows, run_sum, triples, Finset.sum_filter, grid, Finset.sum_product]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [cols, run_sum, Finset.sum_product]
      exact Finset.sum_congr rfl fun c hc =>
        row_spec (Finset.mem_Ioc.mp hb).1 (Finset.mem_Ioc.mp hc).1
    _ = ∑ t ∈ pairs, weight t := (Finset.sum_image coeff_injective).symm
    _ = pairs.card + 100000000 * soluble.card := by
      have hw (t : ℕ × ℕ) : weight t = 1 + (if Everywhere t.1 t.2 then 100000000 else 0) := by
        unfold weight
        split <;> rfl
      simp_rw [hw]
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp [soluble, mul_comm]

theorem counts_of_rows (h : rows 0 177 = 3013700211189) :
    pairs.card = 211189 ∧ obstructed.card = 181052 ∧ soluble.card = 30137 := by
  have hb : pairs.card ≤ 177 * 63 * 2000 := calc
    pairs.card ≤ triples.card := Finset.card_image_le
    _ ≤ grid.card := Finset.card_filter_le _ _
    _ = 177 * 63 * 2000 := by norm_num [grid]
  have hc := Finset.card_filter_add_card_filter_not (s := pairs) (fun t => Everywhere t.1 t.2)
  rw [← soluble, ← obstructed] at hc
  rw [rows_spec] at h
  omega

private theorem run_add (f : ℕ → ℕ) (m n : ℕ) :
    run f 0 (m + n) = run f 0 m + run f m n := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    have ht : run f m (n + 1) = run f m n + f (m + (n + 1)) := rfl
    change run f 0 (m + n + 1) = _
    rw [run, ih, ht, zero_add, Nat.add_assoc, Nat.add_assoc]

theorem rows_add {m n x y : ℕ} (h : rows 0 m = x) (h' : rows m n = y) :
    rows 0 (m + n) = x + y := by
  rw [rows, run_add]
  exact congrArg₂ Nat.add h h'

end Erdos366.Census
