import MathProofs.DyadicRank.WordProduct
import MathProofs.DyadicRank.WordRoute
import MathProofs.DyadicRank.ProjectionCost
import MathProofs.DyadicRank.WordAdjugate

/-! The sparse plan of one factor in residue words. The basis comes from the
word eliminations of WordPlan. For the projection, the integer overlaps are
reduced to words at every reconstruction characteristic and multiplied by the
adjugate of the reduced Gram matrix with accumulation. The adjugate is built
on words at each characteristic coprime to the determinant of the Gram matrix
(WordAdjugate), and the reconstruction list avoids that determinant. The Gram
entries of the plan are charged by WordProbes.

One factor costs at most its probe-free price at the schoolbook exponent, the
adjugates included, times the word rate `gramRate` of WordBasis at the width
of the plan, and the plans of both orientations at every split of a host stay
within `pricesElim N 3` times that rate. -/
noncomputable section
namespace DyadicRank.Bits
open Sparse Finset Matrix
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

omit [Fintype I] [Fintype J] [DecidableEq I] in
/-- An overlap is a count, hence nonnegative. -/
theorem cross_nonneg (R : I → Finset J) (s : Finset I) (x : I) (y : s) : 0 ≤ cross R s x y := by
  rw [cross, of_apply, overlap]
  exact Finset.sum_nonneg fun _ _ => by split <;> norm_num

omit [Fintype I] [DecidableEq I] in
/-- Every overlap of a row with a candidate row counts elements of the shore. -/
theorem cross_bound (R : I → Finset J) (s : Finset I) (x : I) (y : s) :
    cross R s x y ≤ limit J := by
  rw [cross, of_apply, overlap]
  calc (∑ k ∈ R x, if k ∈ R y.val then (1:ℤ) else 0) ≤ ∑ _k ∈ R x, 1 :=
        Finset.sum_le_sum fun k _ => by split <;> norm_num
    _ = ((R x).card : ℤ) := by simp
    _ ≤ limit J := Int.ofNat_le.mpr ((card_le_univ _).trans (le_max_right _ _))

omit [Fintype I] [DecidableEq I] in
/-- The overlaps fit the magnitude bits of WordBasis. -/
theorem cross_lt (R : I → Finset J) (s : Finset I) (x : I) (y : s) :
    (cross R s x y).natAbs < 2 ^ Nat.clog 2 (limit J+1) := by
  have h1 : (cross R s x y).natAbs ≤ limit J :=
    Nat.cast_le.mp
      ((Int.natAbs_of_nonneg (cross_nonneg R s x y)).trans_le (cross_bound R s x y))
  exact h1.trans_lt ((Nat.lt_succ_self _).trans_le (Nat.le_pow_clog (by decide) _))

/-- Every prime of a modulus list whose bound is below the cap at size `n`
fits the word width of `n`, whatever the actual dimension. -/
theorem prime_fits_of (n W B p : ℕ) (hB : B ≤ Gram.cap n W) (hp : p ∈ moduli 1 B) :
    p ≤ 2^(wordWidth n W) := by
  have he : Nat.clog 2 (2 * Gram.cap n W+1) + Nat.clog 2 1 ≤ (n+1) * logs n W := by
    rw [show Nat.clog 2 1 = 0 by simp, add_zero, ← (moduli_spec 1 _ Nat.one_pos).1]
    by_cases hz : n = 0
    · subst n
      have hm : (moduli 1 (Gram.cap 0 W)).length = 2 := by
        rw [(moduli_spec 1 _ Nat.one_pos).1]
        simp only [Gram.cap, Nat.factorial_zero, pow_zero, mul_one]
        decide
      rw [hm]
      exact (show 2 ≤ logs 0 W by unfold logs; omega).trans (Nat.le_mul_of_pos_left _ (by omega))
    · exact (rounds_le le_rfl (Nat.pos_of_ne_zero hz)).trans (Nat.mul_le_mul_right _ (by omega))
  have hm : Nat.clog 2 (2 * B+1) + Nat.clog 2 1 ≤ (n+1) * logs n W :=
    (Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) _).trans he
  refine (prime_bound 1 (Nat.clog 2 (2*B+1)) p hp).trans
    (le_trans (by
      unfold searchLimit
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.succ_le_succ hm))
        (Nat.succ_le_succ (Nat.clog_mono_right 2 (Nat.succ_le_succ hm))))
      (Nat.le_pow_clog (by decide) _))

variable {K : Type} [Fintype K] {p : ℕ} [hpv : Fact p.Prime]

omit [DecidableEq I] [DecidableEq J] in
/-- The product of two word matrices accumulated into zero. -/
private theorem multiplyAdd0_spec (b : ℕ) (h : p ≤ 2^b) (A : Matrix I J (ZMod p))
    (B : Matrix J K (ZMod p)) :
    multiplyAdd b p (words A) (words B) (0 : Matrix I K ℕ) =
      (words (A * B), Fintype.card I * (Fintype.card K * (Fintype.card J * macCost b))) := by
  have hz : A * B + (0 : Matrix I K (ZMod p)) = A * B := by
    ext x y
    rw [Matrix.add_apply, Matrix.zero_apply, add_zero]
  have h0 : words (0 : Matrix I K (ZMod p)) = (0 : Matrix I K ℕ) := by
    ext x y
    simp [words]
  have e := multiplyAdd_spec b h A B (0 : Matrix I K (ZMod p))
  rw [hz, h0] at e
  exact e

variable [DecidableEq K]

/-- The overlaps reduced to words, then one product with accumulation by the
supplied words. The second component counts full-adder columns. -/
def feed (b k p : ℕ) (R : I → Finset J) (s : Finset I) (C : Matrix s s ℕ) : Matrix I s ℕ × ℕ :=
  let a := fun x y => reduce b p k (cross R s x y)
  let t := multiplyAdd b p (Matrix.of fun x y => (a x y).1) C (0 : Matrix I s ℕ)
  (t.1, (∑ x, ∑ y, (a x y).2) + t.2)

omit [Fintype J] [DecidableEq I] in
private theorem feed_pair (b k p : ℕ) (hp : p.Prime) (hb : p ≤ 2^b) (R : I → Finset J)
    (s : Finset I) (A : Matrix s s (ZMod p))
    (hk : ∀ (x : I) (y : s), (cross R s x y).natAbs < 2^k) :
    feed b k p R s (words A) =
      (words (Pivot.over (ZMod p) (cross R s) * A),
       Fintype.card I * (s.card * (4*(b+1)*k) + s.card * (s.card * macCost b))) := by
  have : Fact p.Prime := ⟨hp⟩
  have hA : (Matrix.of fun x y => (reduce b p k (cross R s x y)).1) =
      words (Pivot.over (ZMod p) (cross R s)) := by
    ext x y
    rw [of_apply, words, map_apply, reduce_spec b hb _ _ (hk x y)]
    rfl
  have hmul := multiplyAdd0_spec b hb (I := I) (J := s) (K := s)
    (Pivot.over (ZMod p) (cross R s)) A
  have hc : ∀ (x : I) (y : s), (reduce b p k (cross R s x y)).2 = 4*(b+1)*k := fun x y =>
    congrArg Prod.snd (reduce_spec b hb _ _ (hk x y))
  simp only [feed, hA, hmul, hc, sum_const, card_univ, smul_eq_mul, Fintype.card_coe]
  apply Prod.ext
  · rfl
  · ring

omit [Fintype J] [DecidableEq I] in
/-- The words are those of the modular product. -/
theorem feed_val (b k p : ℕ) (hp : p.Prime) (hb : p ≤ 2^b) (R : I → Finset J) (s : Finset I)
    (A : Matrix s s (ZMod p)) (hk : ∀ (x : I) (y : s), (cross R s x y).natAbs < 2^k) :
    (feed b k p R s (words A)).1 = words (Pivot.over (ZMod p) (cross R s) * A) :=
  (Prod.ext_iff.mp (feed_pair b k p hp hb R s A hk)).1

omit [Fintype J] [DecidableEq I] in
/-- The columns are `4(b+1)k` per overlap and `macCost b` per product term. -/
theorem feed_cost (b k p : ℕ) (hp : p.Prime) (hb : p ≤ 2^b) (R : I → Finset J) (s : Finset I)
    (A : Matrix s s (ZMod p)) (hk : ∀ (x : I) (y : s), (cross R s x y).natAbs < 2^k) :
    (feed b k p R s (words A)).2 =
      Fintype.card I * (s.card * (4*(b+1)*k) + s.card * (s.card * macCost b)) :=
  (Prod.ext_iff.mp (feed_pair b k p hp hb R s A hk)).2

omit [Fintype I] [Fintype J] in
/-- The modular product with the adjugate of the reduced Gram matrix is the
reduction of the integer numerator of the projection. -/
theorem reduce_numerator (p : ℕ) (R : I → Finset J) (s : Finset I) (x : I) (y : s) :
    (Pivot.over (ZMod p) (cross R s) * (Gram.reduce p (gram R s)).adjugate) x y =
      ((numerator R s x y : ℤ) : ZMod p) := by
  let f := Int.castRingHom (ZMod p)
  change (Pivot.over (ZMod p) (cross R s) * (Gram.reduce p (gram R s)).adjugate) x y =
    (((cross R s * (gram R s).adjugate).map f) x y)
  rw [show Pivot.over (ZMod p) (cross R s) = (cross R s).map f from rfl,
    show Gram.reduce p (gram R s) = f.mapMatrix (gram R s) from rfl,
    ← RingHom.map_adjugate, RingHom.mapMatrix_apply, ← Matrix.map_mul]

omit [Fintype J] in
/-- With the adjugate of the reduced Gram matrix, the words are the residues
of the integer numerator of the projection. -/
theorem feed_numerator (b k p : ℕ) (hp : p.Prime) (hb : p ≤ 2^b) (R : I → Finset J) (s : Finset I)
    (hk : ∀ (x : I) (y : s), (cross R s x y).natAbs < 2^k) (x : I) (y : s) :
    ((feed b k p R s (words ((Gram.reduce p (gram R s)).adjugate))).1 x y : ZMod p) =
      (numerator R s x y : ZMod p) := by
  have h : (feed b k p R s (words ((Gram.reduce p (gram R s)).adjugate))).1 x y =
      ZMod.val ((Pivot.over (ZMod p) (cross R s) * (Gram.reduce p (gram R s)).adjugate) x y) := by
    have hv := feed_val b k p hp hb R s ((Gram.reduce p (gram R s)).adjugate) hk
    have e1 : (feed b k p R s (words ((Gram.reduce p (gram R s)).adjugate))).1 x y =
        (Matrix.map (Pivot.over (ZMod p) (cross R s) *
          (Gram.reduce p (gram R s)).adjugate) ZMod.val) x y :=
      congrArg (fun M : Matrix I s ℕ => M x y) hv
    have e2 : (Matrix.map (Pivot.over (ZMod p) (cross R s) *
        (Gram.reduce p (gram R s)).adjugate) ZMod.val) x y =
        ZMod.val ((Pivot.over (ZMod p) (cross R s) *
          (Gram.reduce p (gram R s)).adjugate) x y) := Matrix.map_apply
    rw [e1, e2]
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [h, reduce_numerator p R s x y]
  exact ZMod.natCast_zmod_val _

omit [Fintype J] [DecidableEq I] in
private theorem dotAdd_columns (b p c : ℕ) (u v : s → ℕ) (js : List s) :
    (dotAdd b p c u v js).2 = js.length * macCost b := by
  induction js with
  | nil => simp [dotAdd]
  | cons j js ih =>
    simp only [dotAdd, ih, List.length_cons, Nat.succ_mul, times_cost, plus_cost, macCost,
      productCost]
    ring

omit [Fintype J] [DecidableEq I] in
/-- The columns of the products do not depend on the supplied words:
`4(b+1)k` per overlap and `macCost b` per product term. -/
theorem feed_columns (b k p : ℕ) (R : I → Finset J) (s : Finset I) (C : Matrix s s ℕ) :
    (feed b k p R s C).2 =
      Fintype.card I * (s.card * (4*(b+1)*k) + s.card * (s.card * macCost b)) := by
  have hc : ∀ (x : I) (y : s), (reduce b p k (cross R s x y)).2 = 4*(b+1)*k := by
    intro x y
    unfold reduce
    split
    · exact times_cost b p _ _ _
    · exact times_cost b p _ _ _
  unfold feed multiplyAdd
  simp only [dotAdd_columns, length_toList, card_univ, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, smul_eq_mul]
  simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
  ring

omit [Fintype J] [DecidableEq I] in
/-- One characteristic of the projection costs at most `|I| d²` cubes at the
word rate of WordBasis, for any supplied words and a basis of size `d ≥ 1`. -/
theorem feed_columns_le (b k p : ℕ) (R : I → Finset J) (s : Finset I) (C : Matrix s s ℕ)
    (hd : 1 ≤ s.card) :
    (feed b k p R s C).2 ≤ Fintype.card I * s.card * s.card * perCube b k := by
  rw [feed_columns]
  have hsum : 4*(b+1)*k + macCost b ≤ perCube b k := by
    unfold perCube macCost cellCost productCost
    omega
  have h1 : s.card * (4*(b+1)*k) + s.card * (s.card * macCost b) ≤
      s.card * (s.card * perCube b k) := by
    refine (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hd))
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ le_rfl))).trans ?_
    rw [show s.card * (s.card * (4*(b+1)*k)) + s.card * (s.card * macCost b) =
      s.card * (s.card * (4*(b+1)*k + macCost b)) from by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsum)
  simpa only [mul_assoc] using Nat.mul_le_mul_left _ h1

omit [Fintype J] in
/-- One characteristic of the projection costs at most `|I| d²` cubes at the
word rate of WordBasis, for a basis of size `d ≥ 1`. -/
theorem feed_le (b k p : ℕ) (R : I → Finset J) (s : Finset I) (hd : 1 ≤ s.card) :
    (feed b k p R s (words ((Gram.reduce p (gram R s)).adjugate))).2 ≤
      Fintype.card I * s.card * s.card * perCube b k :=
  feed_columns_le b k p R s _ hd

/-- With the adjugate built on words at a characteristic coprime to the
determinant of the Gram matrix, the fed words are the residues of the integer
numerator of the projection. -/
theorem feed_adjugateWords (b k p : ℕ) (hp : p.Prime) (hb : p ≤ 2^b) (R : I → Finset J)
    (s : Finset I) (hk : Nat.clog 2 (limit J+1) ≤ k)
    (hD : p.Coprime (gram R s).det.natAbs) (x : I) (y : s) :
    ((feed b k p R s (adjugateWords b k p hp R s).1).1 x y : ZMod p) =
      (numerator R s x y : ZMod p) := by
  have hg : ∀ x' y' : s, (gram R s x' y').natAbs < 2^k := fun x' y' =>
    (gram_lt R s x' y').trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  have hx : ∀ (x' : I) (y' : s), (cross R s x' y').natAbs < 2^k := fun x' y' =>
    (cross_lt R s x' y').trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  rw [(adjugateWords_spec b k hp hb R s hg hD).1]
  exact feed_numerator b k p hp hb R s hx x y

/-- The tile products of the projection of one factor at every reconstruction
characteristic in the width of the plan of `|I|+1`, with the adjugates built
on words. The reconstruction characteristics avoid the determinant of the
Gram matrix; a singular Gram matrix has none. -/
def projectWords (R : I → Finset J) (s : Finset I) : ℕ :=
  let b := wordWidth (planWidth (Fintype.card I + 1)) (limit J)
  let k := Nat.clog 2 (limit J+1)
  (List.pmap (fun p (hpr : Nat.Prime p) =>
    (feed b k p R s (adjugateWords b k p hpr R s).1).2 + (adjugateWords b k p hpr R s).2)
    (moduli (gram R s).det.natAbs (radius J s.card)) (moduli_prime _ _)).sum

omit [DecidableEq K] [Fintype K] in
private theorem ceil_cover (a d : ℕ) (hd : 0 < d) : a ≤ Nat.ceil ((a:ℝ)/d) * d := by
  have h := (div_le_iff₀ (show (0:ℝ) < d by exact_mod_cast hd)).mp (Nat.le_ceil ((a:ℝ)/d))
  exact_mod_cast h

omit [DecidableEq K] [Fintype K] in
private theorem cubes_cover (a d : ℕ) (hd : 0 < d) :
    a * d * d ≤ Nat.ceil ((a:ℝ)/d) * d ^ 3 := by
  have hceil := ceil_cover a d hd
  calc a * d * d = (a * d) * d := by ring
    _ ≤ (Nat.ceil ((a:ℝ)/d) * d * d) * d := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hceil)
    _ = Nat.ceil ((a:ℝ)/d) * d ^ 3 := by ring

/-- One reconstruction characteristic of the projection, its adjugate
included, costs at most `|I| d² + 9 d³` cubes of the word rate. -/
theorem characteristic_le (b k p : ℕ) (hp : p.Prime) (hb : p ≤ 2^b) (R : I → Finset J)
    (s : Finset I) (hk : Nat.clog 2 (limit J+1) ≤ k)
    (hD : p.Coprime (gram R s).det.natAbs) :
    (feed b k p R s (adjugateWords b k p hp R s).1).2 + (adjugateWords b k p hp R s).2 ≤
      (Fintype.card I * s.card * s.card + 9 * s.card^3) * perCube b k := by
  have hg : ∀ x' y' : s, (gram R s x' y').natAbs < 2^k := fun x' y' =>
    (gram_lt R s x' y').trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  have hadj := (adjugateWords_spec b k hp hb R s hg hD).2.trans (adjugateCost_le b k s.card)
  rcases Nat.eq_zero_or_pos s.card with h0 | h0
  · rw [h0] at hadj
    have hz : (adjugateWords b k p hp R s).2 = 0 :=
      Nat.le_zero.mp (hadj.trans_eq (by simp))
    rw [feed_columns, hz, h0]
    simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.pow_succ, Nat.pow_zero]
    exact Nat.le_refl _
  · exact (add_le_add (feed_columns_le b k p R s _ h0) hadj).trans_eq (by ring)

omit [DecidableEq K] [Fintype K] in
private theorem sum_bound_pmap (P : ℕ → Prop) (f : ∀ p, P p → ℕ) (l : List ℕ)
    (H : ∀ p ∈ l, P p) (K : ℕ) (h : ∀ p (hp : p ∈ l), f p (H p hp) ≤ K) :
    (List.pmap f l H).sum ≤ l.length * K := by
  induction l with
  | nil => simp [List.pmap]
  | cons a l ih =>
    have h1 : (List.pmap f (a :: l) H).sum =
        f a (H a List.mem_cons_self) +
          (List.pmap f l (fun p hp => H p (List.mem_cons_of_mem a hp))).sum := rfl
    refine (le_of_eq h1).trans ?_
    rw [List.length_cons, Nat.succ_mul]
    have h2 := Nat.add_le_add (h a List.mem_cons_self)
      (ih (fun p hp => H p (List.mem_cons_of_mem a hp))
        (fun p hp => h p (List.mem_cons_of_mem a hp)))
    omega

omit [DecidableEq K] [Fintype K] in
/-- The tile products of the projection with their adjugates stay within the
abstract projection price and adjugate price at the schoolbook exponent times
the word rate of the plan of `|I|+1`. -/
theorem projectWords_le (R : I → Finset J) (s : Finset I) :
    ((projectWords R s : ℕ) : ℝ) ≤
      (projectionPrice J (Fintype.card I) s.card 3 + adjugatePrice J s.card) *
        gramRate (planWidth (Fintype.card I + 1)) (limit J) := by
  let b := wordWidth (planWidth (Fintype.card I + 1)) (limit J)
  let k := Nat.clog 2 (limit J+1)
  have hcap : radius J s.card ≤ Gram.cap (Fintype.card I + 1) (limit J) := by
    refine (radius_le J s.card).trans ?_
    have hle : s.card + 1 ≤ Fintype.card I + 1 := Nat.succ_le_succ (card_le_univ s)
    exact Nat.mul_le_mul (Nat.factorial_le hle)
      (Nat.pow_le_pow_right (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hle)
  have hD : (gram R s).det.natAbs ≤ Gram.cap (Fintype.card I + 1) (limit J) := by
    have h1 : (gram R s).det.natAbs ≤ Gram.cap s.card (limit J) := by
      have h := Gram.det_bound (gram R s) (limit J) (Sparse.gram_bound R s)
      rw [Int.abs_eq_natAbs, Fintype.card_coe] at h
      exact Int.ofNat_le.mp h
    refine h1.trans ?_
    have hle : s.card ≤ Fintype.card I + 1 := by
      have := card_le_univ s
      omega
    exact Nat.mul_le_mul (Nat.factorial_le hle)
      (Nat.pow_le_pow_right (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hle)
  have hchar : ∀ p (hp : p ∈ moduli (gram R s).det.natAbs (radius J s.card))
      (hpr : p.Prime),
      (feed b k p R s (adjugateWords b k p hpr R s).1).2 + (adjugateWords b k p hpr R s).2 ≤
        (Fintype.card I * s.card * s.card + 9 * s.card^3) * perCube b k := by
    intro p hp hpr
    rcases Nat.eq_zero_or_pos (gram R s).det.natAbs with h0 | hpos
    · rw [h0, moduli_zero] at hp
      exact absurd hp List.not_mem_nil
    · obtain ⟨_, hco⟩ := (moduli_spec _ (radius J s.card) hpos).2.2.1 p hp
      have hfit : p ≤ 2^b := prime_fits_det _ _ _ _ p hcap hD hp
      exact characteristic_le b k p hpr hfit R s le_rfl hco
  have hsum : projectWords R s ≤ (moduli (gram R s).det.natAbs (radius J s.card)).length *
      ((Fintype.card I * s.card * s.card + 9 * s.card^3) * perCube b k) := by
    simp only [projectWords]
    have hs := sum_bound_pmap (fun p => Nat.Prime p)
      (fun p (hpr : p.Prime) =>
        (feed b k p R s (adjugateWords b k p hpr R s).1).2 + (adjugateWords b k p hpr R s).2)
      (moduli (gram R s).det.natAbs (radius J s.card))
      (moduli_prime _ _)
      ((Fintype.card I * s.card * s.card + 9 * s.card^3) * perCube b k)
      (fun p hp => hchar p hp (moduli_prime _ _ p hp))
    exact hs
  rcases Nat.eq_zero_or_pos (gram R s).det.natAbs with h0 | hpos
  · have hz : projectWords R s = 0 := by
      simp [projectWords, h0, moduli_zero]
    rw [hz, Nat.cast_zero]
    exact mul_nonneg (add_nonneg (projectionPrice_nonneg _ _ _ _) (adjugatePrice_nonneg _ _))
      (by positivity)
  · rcases Nat.eq_zero_or_pos s.card with h0 | h0
    · have hz : projectWords R s = 0 := by
        rw [h0] at hsum
        exact Nat.le_zero.mp (hsum.trans_eq (by simp))
      have hp : projectionPrice J (Fintype.card I) 0 3 = 0 := by simp [projectionPrice]
      have ha : adjugatePrice J 0 = 0 := by simp [adjugatePrice]
      rw [hz, h0, hp, ha]
      simp
    · have e3 : (3 : ℝ) = ((3 : ℕ) : ℝ) := rfl
      have htle : tiled (Fintype.card I : ℝ) (s.card : ℝ) (s.card : ℝ) 3 =
          ((Nat.ceil ((Fintype.card I : ℝ)/s.card) * s.card ^ 3 : ℕ) : ℝ) := by
        unfold tiled blocks
        rw [div_self (by exact_mod_cast h0.ne'), Nat.ceil_one, mul_one, e3, Real.rpow_natCast,
          Nat.cast_mul, Nat.cast_pow]
      have hcub := cubes_cover (Fintype.card I) s.card h0
      have hlen : (moduli (gram R s).det.natAbs (radius J s.card)).length =
          (moduli 1 (radius J s.card)).length := by
        rw [(moduli_spec _ _ hpos).1, (moduli_spec 1 _ Nat.one_pos).1]
      refine (Nat.cast_le.mpr hsum).trans ?_
      have hg : ((perCube b k : ℕ) : ℝ) = gramRate (planWidth (Fintype.card I + 1)) (limit J) := rfl
      rw [← hg]
      have e1 : (((moduli (gram R s).det.natAbs (radius J s.card)).length *
        ((Fintype.card I * s.card * s.card + 9 * s.card^3) * perCube b k) : ℕ) : ℝ) =
        ((moduli (gram R s).det.natAbs (radius J s.card)).length : ℝ) *
          (((Fintype.card I * s.card * s.card + 9 * s.card^3 : ℕ) : ℝ) *
            ((perCube b k : ℕ) : ℝ)) := by push_cast; ring
      rw [e1, hlen]
      have hnn : 0 ≤ ((perCube b k : ℕ) : ℝ) := Nat.cast_nonneg _
      have h1 : ((Fintype.card I * s.card * s.card : ℕ) : ℝ) ≤
          ((Nat.ceil ((Fintype.card I : ℝ)/s.card) * s.card ^ 3 : ℕ) : ℝ) := Nat.cast_le.mpr hcub
      have h2 : ((9 * s.card^3 : ℕ) : ℝ) = 9 * ((s.card^3 : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat]
      have h3 : ((Fintype.card I * s.card * s.card + 9 * s.card^3 : ℕ) : ℝ) =
          ((Fintype.card I * s.card * s.card : ℕ) : ℝ) + ((9 * s.card^3 : ℕ) : ℝ) :=
        Nat.cast_add _ _
      have hc' : ((Fintype.card I * s.card * s.card + 9 * s.card^3 : ℕ) : ℝ) ≤
          ((Nat.ceil ((Fintype.card I : ℝ)/s.card) * s.card ^ 3 : ℕ) : ℝ) +
            9 * ((s.card^3 : ℕ) : ℝ) := by
        rw [h3, h2]
        exact add_le_add_left h1 _
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc' hnn)
        (by positivity)).trans ?_
      unfold projectionPrice adjugatePrice
      split
      · next h => exact absurd h (by omega)
      · rw [htle]
        simp only [Nat.cast_mul, Nat.cast_pow]
        ring_nf
        exact le_refl _

end DyadicRank.Bits

namespace DyadicRank.Sparse
open Bits Finset
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem charge_nonneg (R : I → Finset J) (w : ℝ) (s : Finset I) : 0 ≤ charge R w s := by
  unfold charge probes
  positivity

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem bill_nonneg (R : I → Finset J) (w : ℝ) (p : Plan I) : 0 ≤ bill R w p := by
  unfold bill
  exact List.sum_nonneg fun t ht => by
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp ht
    exact charge_nonneg R w s

theorem factorPrice_nonneg (R : I → Finset J) (o : Order I) (w : ℝ) : 0 ≤ factorPrice R o w := by
  simp only [factorPrice]
  exact add_nonneg (add_nonneg (add_nonneg (bill_nonneg R w (plan R o))
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) (projectionPrice_nonneg J _ _ _))
    (adjugatePrice_nonneg J _)

/-- The basis of one factor and the columns of its word plan: the eliminations
of all merges and the tile products of the projection with its adjugates at
every characteristic. The Gram entries of the merges are not part of it. -/
def factorWords (R : I → Finset J) (o : Order I) : Finset I × ℕ :=
  let t := wordTree (limit J) (overlap R) (depth o) o.vertices
  (t.1, t.2 + projectWords R t.1)

/-- The word plan returns the basis of the abstract plan, and its columns stay
within the probe-free factor price at the schoolbook exponent, the adjugates
included, times `gramRate` of the plan of `|I|+1`. -/
theorem factorWords_spec (R : I → Finset J) (o : Order I) :
    (factorWords R o).1 = (plan R o).ids ∧
    ((factorWords R o).2 : ℝ) ≤
      factorElim R o 3 * gramRate (planWidth (Fintype.card I + 1)) (limit J) := by
  obtain ⟨he, hc⟩ := tree_elim_price R (depth o) o.vertices
  have hp := projectWords_le R ((tree R (depth o) o.vertices).ids)
  have hmono : gramRate (Fintype.card I) (limit J) ≤
      gramRate (planWidth (Fintype.card I + 1)) (limit J) :=
    Route.rate_le _ _ _ (by unfold planWidth; omega)
  have h1 : (((wordTree (limit J) (overlap R) (depth o) o.vertices).2 : ℕ) : ℝ) ≤
      elimBill J 3 (tree R (depth o) o.vertices) * gramRate (planWidth (Fintype.card I + 1)) (limit J) :=
    hc.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hmono) (elimBill_nonneg J 3 _))
  have hn : (0:ℝ) ≤ (((tree R (depth o) o.vertices).ids.card : ℕ) : ℝ) * (mass R univ : ℝ) *
      gramRate (planWidth (Fintype.card I + 1)) (limit J) := by positivity
  refine ⟨by simp [factorWords, plan, he], ?_⟩
  have e : ((factorWords R o).2 : ℕ) = (wordTree (limit J) (overlap R) (depth o) o.vertices).2 +
      projectWords R (wordTree (limit J) (overlap R) (depth o) o.vertices).1 := rfl
  rw [e, he]
  push_cast
  refine (add_le_add h1 hp).trans ?_
  simp only [factorElim, plan, add_mul]
  linarith

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The word columns of the plan of one directed cut, without its Gram
entries. -/
def cutWords (N : V → List V) (s t : Finset V) : ℕ :=
  (factorWords (support N s t) (listing s)).2

theorem cutWords_le (N : V → List V) (s t : Finset V) :
    ((cutWords N s t : ℕ) : ℝ) ≤
      cutElim N 3 s t * gramRate (planWidth (Fintype.card V + 1)) (limit V) := by
  obtain ⟨_, h⟩ := factorWords_spec (support N s t) (listing s)
  rw [Fintype.card_coe] at h
  rw [cutWords, cutElim]
  refine h.trans ?_
  exact mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Route.rate_le (planWidth (s.card + 1)) (planWidth (Fintype.card V + 1))
      (limit V) (by unfold planWidth; exact Nat.mul_le_mul_left 2 (Nat.succ_le_succ (card_le_univ s)))))
    (factorElim_nonneg (support N s t) (listing s) 3)

/-- The word columns of the plans of both orientations at every split. -/
def pricesWords (N : V → List V) : ℕ → List V → ℕ
  | 0, _ => 0
  | d+1, vs =>
    let l := left vs
    let r := right vs
    pricesWords N d l + pricesWords N d r +
      cutWords N l.toFinset r.toFinset + cutWords N r.toFinset l.toFinset

/-- The plans of every cut in both orientations stay within the probe-free
prices at the schoolbook exponent, the adjugates included, times the word
rate of the plan of `|V|+1`. -/
theorem pricesWords_le (N : V → List V) (d : ℕ) (vs : List V) :
    ((pricesWords N d vs : ℕ) : ℝ) ≤
      pricesElim N 3 d vs * gramRate (planWidth (Fintype.card V + 1)) (limit V) := by
  induction d generalizing vs with
  | zero => simp [pricesWords, pricesElim]
  | succ d ih =>
    rw [pricesWords, pricesElim]
    push_cast
    have hle : (((pricesWords N d (left vs) : ℕ) : ℝ) +
          ((pricesWords N d (right vs) : ℕ) : ℝ) +
          ((cutWords N (left vs).toFinset (right vs).toFinset : ℕ) : ℝ) +
          ((cutWords N (right vs).toFinset (left vs).toFinset : ℕ) : ℝ)) ≤
        (pricesElim N 3 d (left vs) * gramRate (planWidth (Fintype.card V + 1)) (limit V) +
          pricesElim N 3 d (right vs) * gramRate (planWidth (Fintype.card V + 1)) (limit V) +
          cutElim N 3 (left vs).toFinset (right vs).toFinset *
            gramRate (planWidth (Fintype.card V + 1)) (limit V)) +
        (cutElim N 3 (right vs).toFinset (left vs).toFinset *
          gramRate (planWidth (Fintype.card V + 1)) (limit V)) :=
      add_le_add (add_le_add (add_le_add (ih (left vs)) (ih (right vs))) (cutWords_le N _ _))
        (cutWords_le N _ _)
    refine hle.trans_eq ?_
    ring

end DyadicRank.Sparse
