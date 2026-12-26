import MathProofs.DyadicRank.WordProduct
import MathProofs.DyadicRank.WordRoute
import MathProofs.DyadicRank.ProjectionCost
import MathProofs.DyadicRank.WordAdjugate
import MathProofs.DyadicRank.Singular
import MathProofs.DyadicRank.Radix

/-! The sparse plan of one factor in residue words. The basis comes from the
word eliminations of WordPlan. For the projection, the integer overlaps are
reduced to words at every reconstruction characteristic and multiplied by the
adjugate of the reduced Gram matrix built on words (WordAdjugate); the
reconstruction list avoids that determinant. The projection returns, with its
columns, the pairs of each characteristic and the words fed at it. The fed
words are the residues of the integer numerator, and the signed CRT of these
residues over the reconstruction characteristics is the stored integer table
of the plan: the word-level analogue of `table_eq`. The stored table is then
reconstructed from the fed words, per entry, by the mixed-radix signed CRT of
Section 17 (`Radix.recover`), and charged once per factor within the CRT
price; with the layout of its accesses — per characteristic the fed word read
and the partial residue read and written, then the entry written — it stays
within twice that price and an address and a control step per access
(`tableLog`, `tableEntryLaid`, `tableWordsLaid`, `crtAddressPrice`). The columns split into the tile products, the adjugates and the
reconstruction; the adjugates are charged once per factor, at the adjugate
price. The Gram entries of the plan are charged by WordProbes.

One factor costs at most its probe-free factor price at the schoolbook
exponent, the adjugates and the reconstruction included, times the word rate
`gramRate` of WordBasis at the width of the plan, and the plans of both
orientations at every split of a host stay within `pricesElim N 3` times that
rate. -/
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

/-- The rectangular product can read an integer block without its supports. -/
def feedBlock (b k p : ℕ) (M : Matrix I J ℤ) (C : Matrix J J ℕ) : Matrix I J ℕ × ℕ :=
  let a := blockWords b k p M
  let t := multiplyAdd b p a.1 C (0 : Matrix I J ℕ)
  (t.1, a.2 + t.2)

/-- The overlaps reduced to words, then one product with accumulation by the
supplied words. The second component counts full-adder columns. -/
def feed (b k p : ℕ) (R : I → Finset J) (s : Finset I) (C : Matrix s s ℕ) : Matrix I s ℕ × ℕ :=
  feedBlock b k p (cross R s) C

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
  simp only [feed, feedBlock, blockWords, hA, hmul, hc, sum_const, card_univ, smul_eq_mul, Fintype.card_coe]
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
  unfold feed feedBlock blockWords multiplyAdd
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

/-- Projection at any prime, including those dividing the Gram determinant. -/
theorem feed_gramCofactorWords (b k p : ℕ) (hp : p.Prime) (hb : p ≤ 2^b) (R : I → Finset J)
    (s : Finset I) (hk : Nat.clog 2 (limit J+1) ≤ k) (x : I) (y : s) :
    ((feed b k p R s (gramCofactorWords b k p hp R s).1).1 x y : ZMod p) =
      (numerator R s x y : ZMod p) := by
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  rw [(gramCofactorWords_spec b k hp hb R s
    (fun i j => (gram_lt R s i j).trans_le hpow)).1]
  exact feed_numerator b k p hp hb R s (fun i j => (cross_lt R s i j).trans_le hpow) x y

/-! ### The projection in words, its value and its three charges -/

/-- One reconstruction characteristic of a basis on words: the prime, the
words of the adjugate of the reduced Gram matrix, the words fed by them (the
tile products of the projection at the characteristic) and the columns of the
adjugate and of the tile products. -/
structure CharWords (I : Type) [Fintype I] (s : Finset I) where
  /-- The reconstruction prime. -/
  prime : ℕ
  /-- The words of the adjugate of the reduced Gram matrix. -/
  adjugate : Matrix s s ℕ
  /-- The words of the tile products of the projection. -/
  fed : Matrix I s ℕ
  /-- The columns of the adjugate. -/
  adjugateColumns : ℕ
  /-- The columns of the tile products. -/
  fedColumns : ℕ

/-- The reconstruction characteristics of a basis with their primality: the
primes of the signed CRT list at the radius that avoid the determinant of the
Gram matrix. A singular Gram matrix has none. -/
def characteristics (R : I → Finset J) (s : Finset I) : List {p : ℕ // p.Prime} :=
  List.pmap (fun p hpr => ⟨p, hpr⟩) (moduli (gram R s).det.natAbs (radius J s.card))
    (moduli_prime _ _)

omit [Fintype I] [Fintype K] [DecidableEq K] in
theorem characteristics_length (R : I → Finset J) (s : Finset I) :
    (characteristics R s).length = (moduli (gram R s).det.natAbs (radius J s.card)).length :=
  List.length_pmap

omit [Fintype I] [Fintype K] [DecidableEq K] in
theorem characteristics_mem (R : I → Finset J) (s : Finset I) (q : {p : ℕ // p.Prime}) :
    q ∈ characteristics R s ↔ q.val ∈ moduli (gram R s).det.natAbs (radius J s.card) := by
  constructor
  · intro h
    obtain ⟨a, ha, he⟩ := List.mem_pmap.mp h
    have : a = q.val := congrArg Subtype.val he
    rw [← this]
    exact ha
  · intro h
    exact List.mem_pmap.mpr ⟨q.val, h, rfl⟩

omit [Fintype K] [DecidableEq K] in
/-- The words of the projection at one reconstruction characteristic: the
adjugate of the reduced Gram matrix on words and the tile products fed by it,
with the columns of both. -/
def charWords (b k : ℕ) (R : I → Finset J) (s : Finset I) (p : {p : ℕ // p.Prime}) :
    CharWords I s :=
  let A := adjugateWords b k p.val p.property R s
  let F := feed b k p.val R s A.1
  ⟨p.val, A.1, F.1, A.2, F.2⟩

omit [Fintype K] [DecidableEq K] in
/-- The residue at `p` of an entry of the words of a list of pairs: the word
of the first pair at the prime, zero at a prime without a pair. -/
def entryResidue {s : Finset I} (x : I) (y : s) : List (ℕ × Matrix I s ℕ) → (p : ℕ) → ZMod p
  | [], _ => 0
  | (q, W) :: l, p => if q = p then (W x y : ZMod p) else entryResidue x y l p

omit [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] in
/-- At a prime with a pair in the list, the residue is the common value at
that prime of the words of all its pairs. -/
theorem entryResidue_eq {s : Finset I} (x : I) (y : s) (l : List (ℕ × Matrix I s ℕ)) (p : ℕ) (z : ℤ)
    (hm : ∃ W, (p, W) ∈ l)
    (hv : ∀ q ∈ l, q.1 = p → ((q.2 x y : ℕ) : ZMod p) = (z : ZMod p)) :
    entryResidue x y l p = (z : ZMod p) := by
  induction l with
  | nil => obtain ⟨W, hW⟩ := hm; exact absurd hW List.not_mem_nil
  | cons h l ih =>
    obtain ⟨q, W⟩ := h
    simp only [entryResidue]
    split
    · next h =>
      exact hv (q, W) List.mem_cons_self h
    · next h =>
      refine ih ?_ ?_
      · obtain ⟨W', hW'⟩ := hm
        rcases List.mem_cons.mp hW' with he | he
        · exact absurd (congrArg Prod.fst he : p = q) (fun e => h e.symm)
        · exact ⟨W', he⟩
      · intro q' hq' hm'
        exact hv q' (List.mem_cons_of_mem _ hq') hm'

/-! ### The reconstruction of an entry from the fed words -/

omit [Fintype K] [DecidableEq K] in
private theorem adc_columns (b x y c : ℕ) : (adc b x y c).2 = b := by
  induction b generalizing x y c with
  | zero => rfl
  | succ b ih =>
    simp only [adc, ih]

omit [Fintype K] [DecidableEq K] in
private theorem power_columns (b p x : ℕ) : ∀ (k y : ℕ), (power b p x k y).2 = 2 * k * productCost b := by
  intro k
  induction k with
  | zero => intro y; simp [power]
  | succ k ih =>
    intro y
    simp only [power, ih, times_cost]
    unfold productCost
    ring

omit [Fintype K] [DecidableEq K] in
private theorem subtract_columns (b p x y : ℕ) :
    (WordSieve.subtract b p x y).2 = productCost b + WordSieve.addCost b := by
  simp only [WordSieve.subtract, times_cost, plus_cost, WordSieve.addCost]
  unfold productCost
  ring

omit [Fintype K] [DecidableEq K] in
private theorem digit_columns (b k B m x q y : ℕ) :
    (Radix.digit b k B m x q y).2 = Radix.digitCost b k := by
  simp only [Radix.digit, Radix.reduceNat, reciprocal, times_cost, plus_cost, subtract_columns,
    power_columns, Radix.digitCost, WordSieve.addCost]
  unfold productCost
  ring

omit [Fintype K] [DecidableEq K] in
private theorem wide_columns (k x : ℕ) : ∀ (b y : ℕ), (Wide.multiply k x b y).2 = 2 * k * b := by
  intro b
  induction b with
  | zero => intro y; rfl
  | succ b ih =>
    intro y
    simp only [Wide.multiply, ih, adc_columns]
    ring

omit [Fintype K] [DecidableEq K] in
private theorem step_columns (b k B q y : ℕ) (s : Radix.State) :
    (Radix.step b k B q y s).columns = s.columns + Radix.fee b k := by
  simp only [Radix.step, digit_columns, wide_columns, adc_columns]
  unfold Radix.fee Radix.digitCost productCost
  ring

omit [Fintype K] [DecidableEq K] in
private theorem accumulate_columns (b k B : ℕ) (v : ℕ → ℕ) (qs : List ℕ) :
    (Radix.accumulate b k B v qs).columns = qs.length * Radix.fee b k := by
  induction qs with
  | nil => simp [Radix.accumulate]
  | cons q qs ih =>
    simp only [Radix.accumulate, step_columns, ih, List.length_cons, Nat.succ_mul]

omit [Fintype K] [DecidableEq K] in
/-- The columns of the mixed-radix reconstruction do not depend on its words:
one step's fee per modulus and one column per bit of the width for the
decode. -/
theorem recover_columns (b k B : ℕ) (v : ℕ → ℕ) (qs : List ℕ) :
    (Radix.recover b k B v qs).2 = qs.length * Radix.fee b k + k := by
  simp only [Radix.recover, accumulate_columns, Wide.finish, adc_columns]

omit [Fintype K] [DecidableEq K] in
/-- The columns of one entry of the stored table reconstructed over a list of
`ℓ` characteristics at word width `b`: the mixed-radix steps at the width
`b·ℓ+1`, which holds the product of the list, and the final decode. -/
def tableEntryColumns (b ℓ : ℕ) : ℕ := ℓ * Radix.fee b (b * ℓ + 1) + (b * ℓ + 1)

omit [Fintype K] [DecidableEq K] in
/-- One entry of the stored table of a basis reconstructed from the words fed
at a list of primes: the mixed-radix signed CRT of Section 17 over the
reconstruction characteristics at the words of the entry. -/
def entryTable (b : ℕ) (R : I → Finset J) (s : Finset I) (l : List (ℕ × Matrix I s ℕ))
    (x : I) (y : s) : ℤ × ℕ :=
  Radix.recover b (b * (moduli (gram R s).det.natAbs (radius J s.card)).length + 1)
    (radius J s.card)
    (fun q => (entryResidue x y l q).val)
    (moduli (gram R s).det.natAbs (radius J s.card))

omit [Fintype I] [Fintype K] [DecidableEq K] in
/-- The columns of one reconstructed entry are those of its steps and its
decode. -/
theorem entryTable_cost (b : ℕ) (R : I → Finset J) (s : Finset I) (l : List (ℕ × Matrix I s ℕ))
    (x : I) (y : s) :
    (entryTable b R s l x y).2 =
      tableEntryColumns b (moduli (gram R s).det.natAbs (radius J s.card)).length := by
  simp only [entryTable, recover_columns, tableEntryColumns]

omit [Fintype K] [DecidableEq K] in
/-- The stored table of a basis reconstructed from the words fed at a list of
primes, with the columns of its entries. -/
def tableWords (b : ℕ) (R : I → Finset J) (s : Finset I) (l : List (ℕ × Matrix I s ℕ)) :
    Matrix I s ℤ × ℕ :=
  (Matrix.of fun x y => (entryTable b R s l x y).1, ∑ x, ∑ y, (entryTable b R s l x y).2)

omit [Fintype K] [DecidableEq K] in
/-- The columns of the reconstructed table are those of its entries. -/
theorem tableWords_cost (b : ℕ) (R : I → Finset J) (s : Finset I) (l : List (ℕ × Matrix I s ℕ)) :
    (tableWords b R s l).2 =
      Fintype.card I * s.card *
        tableEntryColumns b (moduli (gram R s).det.natAbs (radius J s.card)).length := by
  simp only [tableWords, entryTable_cost, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.cast_id, Fintype.card_coe]
  ring

/-! ### The layout of the reconstruction -/

/-- The accesses of the mixed-radix reconstruction of one entry over a list of
`ℓ` characteristics, at word width `b` and state width `k`: per step the read
of the fed word, of `b` bits, and the read and the write of the partial
residue, of `k` bits each, and then the write of the reconstructed entry. -/
def tableLog (b k ℓ : ℕ) : List ℕ := (List.range ℓ).flatMap (fun _ => [b, k, k]) ++ [k]

/-- The bits read or written by the reconstruction: per characteristic the fed
word and the partial residue twice, and the entry once. -/
theorem tableLog_sum (b k ℓ : ℕ) : (tableLog b k ℓ).sum = ℓ * (b + 2 * k) + k := by
  induction ℓ with
  | zero => simp [tableLog]
  | succ ℓ ih =>
    simp only [tableLog, List.range_succ, List.flatMap_append] at ih ⊢
    simp only [List.sum_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.sum_cons, List.sum_nil] at ih ⊢
    have e : (ℓ + 1) * (b + 2 * k) = ℓ * (b + 2 * k) + (b + 2 * k) := by ring
    omega

/-- The reconstruction makes three accesses per characteristic and one write of
the entry. -/
theorem tableLog_length (b k ℓ : ℕ) : (tableLog b k ℓ).length = 3 * ℓ + 1 := by
  induction ℓ with
  | zero => simp [tableLog]
  | succ ℓ ih =>
    simp only [tableLog, List.range_succ, List.flatMap_append] at ih ⊢
    simp only [List.length_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_cons, List.length_nil] at ih ⊢
    omega

/-- One reconstructed entry with its layout: the mixed-radix steps and the
decode at the width `b·ℓ+1`, the bits read or written, an address of `α` bits
and one control step per access, as in Section 24. -/
def tableEntryLaid (b ℓ α : ℕ) : ℕ :=
  tableEntryColumns b ℓ + (tableLog b (b * ℓ + 1) ℓ).sum +
    (α + 1) * (tableLog b (b * ℓ + 1) ℓ).length

/-- The columns of one laid entry of the reconstruction. -/
theorem tableEntryLaid_eq (b ℓ α : ℕ) :
    tableEntryLaid b ℓ α = ℓ * Radix.fee b (b * ℓ + 1) + (b * ℓ + 1) +
      (ℓ * (b + 2 * (b * ℓ + 1)) + (b * ℓ + 1)) + (α + 1) * (3 * ℓ + 1) := by
  simp only [tableEntryLaid, tableEntryColumns, tableLog_sum, tableLog_length]

/-- With its layout one reconstructed entry costs at most twice the columns of
its steps and its decode, and an address of `α` bits and a control step per
access. -/
theorem tableEntryLaid_le (b ℓ α : ℕ) :
    tableEntryLaid b ℓ α ≤ 2 * tableEntryColumns b ℓ + (α + 1) * (3 * ℓ + 1) := by
  have hfee : b + 2 * (b * ℓ + 1) ≤ Radix.fee b (b * ℓ + 1) := by
    have hb : b ≤ 12 * (b + 1) * (b * ℓ + 1) := by
      calc b ≤ 12 * (b + 1) * 1 := by omega
        _ ≤ 12 * (b + 1) * (b * ℓ + 1) := Nat.mul_le_mul_left _ (by omega)
    have e : Radix.fee b (b * ℓ + 1) = 12 * (b + 1) * (b * ℓ + 1) + 4 * (b + 1) +
        (2 * b + 2) * productCost b + 4 * (b * ℓ + 1) * b + 3 * (b * ℓ + 1) := by
      simp only [Radix.fee, Radix.digitCost, WordSieve.addCost]
      ring
    omega
  have hstep : ℓ * (b + 2 * (b * ℓ + 1)) ≤ ℓ * Radix.fee b (b * ℓ + 1) :=
    Nat.mul_le_mul_left _ hfee
  rw [tableEntryLaid_eq]
  unfold tableEntryColumns
  omega

/-- The stored table of a basis reconstructed from the fed words with the
layout of its accesses: the same table, and for columns the laid entries. -/
def tableWordsLaid (b α : ℕ) (R : I → Finset J) (s : Finset I)
    (l : List (ℕ × Matrix I s ℕ)) : Matrix I s ℤ × ℕ :=
  ((tableWords b R s l).1,
    Fintype.card I * s.card *
      tableEntryLaid b (moduli (gram R s).det.natAbs (radius J s.card)).length α)

/-- The laid reconstruction returns the reconstructed table. -/
theorem tableWordsLaid_table (b α : ℕ) (R : I → Finset J) (s : Finset I)
    (l : List (ℕ × Matrix I s ℕ)) :
    (tableWordsLaid b α R s l).1 = (tableWords b R s l).1 := rfl

/-- The laid reconstruction of the stored table costs at most twice the columns
of the reconstruction and, per entry, an address of `α` bits and a control step
per access. -/
theorem tableWordsLaid_le (b α : ℕ) (R : I → Finset J) (s : Finset I)
    (l : List (ℕ × Matrix I s ℕ)) :
    (tableWordsLaid b α R s l).2 ≤ 2 * (tableWords b R s l).2 +
      Fintype.card I * s.card *
        ((α + 1) * (3 * (moduli (gram R s).det.natAbs (radius J s.card)).length + 1)) := by
  have h := tableEntryLaid_le b (moduli (gram R s).det.natAbs (radius J s.card)).length α
  calc (tableWordsLaid b α R s l).2
      ≤ Fintype.card I * s.card *
        (2 * tableEntryColumns b (moduli (gram R s).det.natAbs (radius J s.card)).length +
          (α + 1) * (3 * (moduli (gram R s).det.natAbs (radius J s.card)).length + 1)) :=
        Nat.mul_le_mul_left _ h
    _ = 2 * (tableWords b R s l).2 +
        Fintype.card I * s.card *
          ((α + 1) * (3 * (moduli (gram R s).det.natAbs (radius J s.card)).length + 1)) := by
        rw [tableWords_cost]
        ring

omit [Fintype K] [DecidableEq K] in
/-- The projection of a basis in words: for every reconstruction
characteristic, the pair of the prime and the fed words (the tile products of
the projection at that characteristic); the columns of the tile products at
every characteristic; and the columns of the adjugates at every
characteristic, the adjugate charge of the basis. -/
structure WordProjection (I : Type) [Fintype I] (s : Finset I) where
  /-- The pairs of each reconstruction prime and the words fed at it. -/
  residues : List (ℕ × Matrix I s ℕ)
  /-- The columns of the tile products at every characteristic. -/
  feedColumns : ℕ
  /-- The columns of the adjugates at every characteristic. -/
  adjugateColumns : ℕ
  /-- The columns of the reconstruction of the stored table from the fed words. -/
  tableColumns : ℕ

/-- The columns of the projection in words: the tile products, the adjugates
at every reconstruction characteristic and the reconstruction of the stored
table. -/
def WordProjection.columns {I : Type} [Fintype I] {s : Finset I}
    (w : WordProjection I s) : ℕ :=
  w.feedColumns + w.adjugateColumns + w.tableColumns

omit [Fintype K] [DecidableEq K] in
/-- The projection in words of a basis. At every reconstruction
characteristic, the overlaps reduced to words are multiplied by the adjugate
of the reduced Gram matrix built on words (WordAdjugate). The residues of the
integer numerator at those characteristics are the pairs, and the stored
table is reconstructed from them per entry. -/
def projectWords (R : I → Finset J) (s : Finset I) : WordProjection I s :=
  let b := wordWidth (planWidth (Fintype.card I + 1)) (limit J)
  let k := Nat.clog 2 (limit J+1)
  let cs := (characteristics R s).map (charWords b k R s)
  ⟨cs.map (fun c => (c.prime, c.fed)), (cs.map (fun c => c.fedColumns)).sum,
    (cs.map (fun c => c.adjugateColumns)).sum,
    (tableWords b R s (cs.map (fun c => (c.prime, c.fed)))).2⟩

omit [Fintype K] [DecidableEq K] in
/-- Every pair of the projection is a reconstruction characteristic with the
words fed by the adjugate on words at that characteristic. -/
theorem projectWords_mem (R : I → Finset J) (s : Finset I) (q : ℕ × Matrix I s ℕ)
    (hq : q ∈ (projectWords R s).residues) :
    ∃ hpr : q.1.Prime, q.1 ∈ moduli (gram R s).det.natAbs (radius J s.card) ∧
      q.2 = (feed (wordWidth (planWidth (Fintype.card I + 1)) (limit J)) (Nat.clog 2 (limit J+1)) q.1 R s
        (adjugateWords (wordWidth (planWidth (Fintype.card I + 1)) (limit J)) (Nat.clog 2 (limit J+1)) q.1 hpr R s).1).1 := by
  simp only [projectWords] at hq
  obtain ⟨c, hc, he⟩ := List.mem_map.mp hq
  obtain ⟨p, hp, hc'⟩ := List.mem_map.mp hc
  subst hc'
  subst he
  exact ⟨p.property, (characteristics_mem R s p).mp hp, rfl⟩

omit [Fintype K] [DecidableEq K] in
/-- Every reconstruction characteristic is the prime of a pair of the
projection. -/
theorem projectWords_exists (R : I → Finset J) (s : Finset I) (p : ℕ)
    (hp : p ∈ moduli (gram R s).det.natAbs (radius J s.card)) :
    ∃ W, (p, W) ∈ (projectWords R s).residues := by
  have hm : (⟨p, moduli_prime _ _ p hp⟩ : {p : ℕ // p.Prime}) ∈ characteristics R s :=
    (characteristics_mem R s _).mpr hp
  simp only [projectWords]
  exact ⟨(charWords (wordWidth (planWidth (Fintype.card I + 1)) (limit J)) (Nat.clog 2 (limit J+1)) R s
      ⟨p, moduli_prime _ _ p hp⟩).fed,
    List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, hm, rfl⟩, rfl⟩⟩

omit [Fintype K] [DecidableEq K] in
private theorem radius_det_le (R : I → Finset J) (s : Finset I) :
    radius J s.card ≤ Gram.cap (Fintype.card I + 1) (limit J) ∧
      (gram R s).det.natAbs ≤ Gram.cap (Fintype.card I + 1) (limit J) := by
  have hle : s.card + 1 ≤ Fintype.card I + 1 := Nat.succ_le_succ (card_le_univ s)
  constructor
  · refine (radius_le J s.card).trans ?_
    exact Nat.mul_le_mul (Nat.factorial_le hle)
      (Nat.pow_le_pow_right (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hle)
  · have h1 : (gram R s).det.natAbs ≤ Gram.cap s.card (limit J) := by
      have h := Gram.det_bound (gram R s) (limit J) (Sparse.gram_bound R s)
      rw [Int.abs_eq_natAbs, Fintype.card_coe] at h
      exact Int.ofNat_le.mp h
    refine h1.trans ?_
    have hle : s.card ≤ Fintype.card I + 1 := by
      have := card_le_univ s
      omega
    exact Nat.mul_le_mul (Nat.factorial_le hle)
      (Nat.pow_le_pow_right (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hle)

omit [Fintype K] [DecidableEq K] in
/-- The fed words at each pair of the projection are the residues of the
integer numerator of the projection at the pair's prime. -/
theorem projectWords_residue (R : I → Finset J) (s : Finset I) (x : I) (y : s) :
    ∀ q ∈ (projectWords R s).residues,
      ((q.2 x y : ℕ) : ZMod q.1) = (numerator R s x y : ZMod q.1) := by
  intro q hq
  obtain ⟨hpr, hm, he⟩ := projectWords_mem R s q hq
  rw [he]
  rcases Nat.eq_zero_or_pos (gram R s).det.natAbs with h0 | hpos
  · rw [h0, moduli_zero] at hm
    exact absurd hm List.not_mem_nil
  · obtain ⟨_, hco⟩ := (moduli_spec _ (radius J s.card) hpos).2.2.1 q.1 hm
    have hfit : q.1 ≤ 2 ^ (wordWidth (planWidth (Fintype.card I + 1)) (limit J)) :=
      prime_fits_det _ _ _ _ q.1 (radius_det_le R s).1 (radius_det_le R s).2 hm
    exact feed_adjugateWords _ _ q.1 hpr hfit R s le_rfl hco x y

omit [Fintype K] [DecidableEq K] in
/-- One reconstruction characteristic: the tile products cost at most
`|I| d²` cubes and the adjugate at most `9 d³` cubes of the word rate. -/
theorem charWords_le (b k : ℕ) (R : I → Finset J) (s : Finset I) (q : {p : ℕ // p.Prime})
    (hb : q.val ≤ 2^b) (hk : Nat.clog 2 (limit J+1) ≤ k)
    (hD : q.val.Coprime (gram R s).det.natAbs) :
    (charWords b k R s q).fedColumns ≤ Fintype.card I * s.card * s.card * perCube b k ∧
      (charWords b k R s q).adjugateColumns ≤ 9 * s.card^3 * perCube b k := by
  have hg : ∀ x' y' : s, (gram R s x' y').natAbs < 2^k := fun x' y' =>
    (gram_lt R s x' y').trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  have hadj : (charWords b k R s q).adjugateColumns ≤ 9 * s.card^3 * perCube b k :=
    (adjugateWords_spec b k q.property hb R s hg hD).2.trans (adjugateCost_le b k s.card)
  rcases Nat.eq_zero_or_pos s.card with h0 | h0
  · have hfed : (charWords b k R s q).fedColumns = 0 := by
      have h := feed_columns b k q.val R s (adjugateWords b k q.val q.property R s).1
      simp only [charWords] at h ⊢
      rw [h, h0]
      simp
    rw [hfed]
    exact ⟨Nat.zero_le _, hadj⟩
  · have hfed : (charWords b k R s q).fedColumns ≤ Fintype.card I * s.card * s.card * perCube b k :=
      feed_columns_le b k q.val R s _ h0
    exact ⟨hfed, hadj⟩

omit [Fintype K] [DecidableEq K] in
/-- The adjugate at a reconstruction characteristic and the tile products it
feeds cost at most `|I| d² + 9 d³` cubes of the word rate. -/
theorem characteristic_le (b k p : ℕ) (hp : p.Prime) (hb : p ≤ 2^b) (R : I → Finset J)
    (s : Finset I) (hk : Nat.clog 2 (limit J+1) ≤ k)
    (hD : p.Coprime (gram R s).det.natAbs) :
    (feed b k p R s (adjugateWords b k p hp R s).1).2 + (adjugateWords b k p hp R s).2 ≤
      (Fintype.card I * s.card * s.card + 9 * s.card^3) * perCube b k := by
  let q : {p : ℕ // p.Prime} := ⟨p, hp⟩
  obtain ⟨h1, h2⟩ := charWords_le b k R s q hb hk hD
  exact (add_le_add h1 h2).trans_eq (by ring)

omit [Fintype K] [DecidableEq K] in
private theorem ceil_cover (a d : ℕ) (hd : 0 < d) : a ≤ Nat.ceil ((a:ℝ)/d) * d := by
  have h := (div_le_iff₀ (show (0:ℝ) < d by exact_mod_cast hd)).mp (Nat.le_ceil ((a:ℝ)/d))
  exact_mod_cast h

omit [Fintype K] [DecidableEq K] in
private theorem cubes_cover (a d : ℕ) (hd : 0 < d) :
    a * d * d ≤ Nat.ceil ((a:ℝ)/d) * d ^ 3 := by
  have hceil := ceil_cover a d hd
  calc a * d * d = (a * d) * d := by ring
    _ ≤ (Nat.ceil ((a:ℝ)/d) * d * d) * d := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hceil)
    _ = Nat.ceil ((a:ℝ)/d) * d ^ 3 := by ring

omit [Fintype K] [DecidableEq K] in
private theorem sum_map_le {α : Type} (l : List α) (f : α → ℕ) (c : ℕ)
    (h : ∀ a ∈ l, f a ≤ c) : (l.map f).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a List.mem_cons_self
    have h2 := ih fun b hb => h b (List.mem_cons_of_mem a hb)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

omit [Fintype K] [DecidableEq K] in
/-- The columns of the tile products and the columns of the adjugates, each
at most the length of the reconstruction list times its per-characteristic
cubes of the word rate of the plan of `|I|+1`. -/
private theorem projectWords_sums (R : I → Finset J) (s : Finset I) :
    (projectWords R s).feedColumns ≤
      (moduli (gram R s).det.natAbs (radius J s.card)).length *
        (Fintype.card I * s.card * s.card * perCube (wordWidth (planWidth (Fintype.card I + 1)) (limit J)) (Nat.clog 2 (limit J+1))) ∧
    (projectWords R s).adjugateColumns ≤
      (moduli (gram R s).det.natAbs (radius J s.card)).length *
        (9 * s.card^3 * perCube (wordWidth (planWidth (Fintype.card I + 1)) (limit J)) (Nat.clog 2 (limit J+1))) := by
  have hchar : ∀ c ∈ List.map
      (charWords (wordWidth (planWidth (Fintype.card I + 1)) (limit J)) (Nat.clog 2 (limit J+1)) R s)
      (characteristics R s),
      c.fedColumns ≤
        Fintype.card I * s.card * s.card * perCube (wordWidth (planWidth (Fintype.card I + 1)) (limit J)) (Nat.clog 2 (limit J+1)) ∧
      c.adjugateColumns ≤
        9 * s.card^3 * perCube (wordWidth (planWidth (Fintype.card I + 1)) (limit J)) (Nat.clog 2 (limit J+1)) := by
    intro c hc
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
    have hm := (characteristics_mem R s q).mp hq
    rcases Nat.eq_zero_or_pos (gram R s).det.natAbs with h0 | hpos
    · rw [h0, moduli_zero] at hm
      exact absurd hm List.not_mem_nil
    · obtain ⟨_, hco⟩ := (moduli_spec _ (radius J s.card) hpos).2.2.1 q.val hm
      have hfit : q.val ≤ 2 ^ (wordWidth (planWidth (Fintype.card I + 1)) (limit J)) :=
        prime_fits_det _ _ _ _ q.val (radius_det_le R s).1 (radius_det_le R s).2 hm
      exact charWords_le _ _ R s q hfit le_rfl hco
  constructor
  · simp only [projectWords]
    refine (sum_map_le (List.map (charWords _ _ R s) (characteristics R s)) (fun c => c.fedColumns) _
      fun c hc => (hchar c hc).1).trans_eq ?_
    rw [List.length_map, characteristics_length]
  · simp only [projectWords]
    refine (sum_map_le (List.map (charWords _ _ R s) (characteristics R s)) (fun c => c.adjugateColumns) _
      fun c hc => (hchar c hc).2).trans_eq ?_
    rw [List.length_map, characteristics_length]

omit [Fintype I] [Fintype K] [DecidableEq K] in
/-- The reconstruction list of a basis has the length of the unrestricted
list at its radius. -/
private theorem reconstruction_length {R : I → Finset J} {s : Finset I}
    (hpos : 0 < (gram R s).det.natAbs) :
    (moduli (gram R s).det.natAbs (radius J s.card)).length =
      (moduli 1 (radius J s.card)).length := by
  rw [(moduli_spec _ (radius J s.card) hpos).1, (moduli_spec 1 _ Nat.one_pos).1]

/-! ### The value and the columns of the reconstruction -/

omit [Fintype I] [Fintype K] [DecidableEq K] in
/-- At a basis with a nonzero Gram determinant and primes of the reconstruction
list that fit the word width, the entry reconstructed from the fed words is
the signed CRT of the words of the entry, in the columns of its steps and its
decode. -/
theorem entryTable_value (b : ℕ) (R : I → Finset J) (s : Finset I) (l : List (ℕ × Matrix I s ℕ))
    (x : I) (y : s) (hpos : 0 < (gram R s).det.natAbs)
    (hb : ∀ q ∈ moduli (gram R s).det.natAbs (radius J s.card), q ≤ 2^b) :
    entryTable b R s l x y =
      (signedCRT (moduli (gram R s).det.natAbs (radius J s.card))
        (moduli_spec _ _ hpos).2.1 (radius J s.card) (entryResidue x y l),
        tableEntryColumns b (moduli (gram R s).det.natAbs (radius J s.card)).length) := by
  obtain ⟨_, hco, _, hsize⟩ := moduli_spec _ (radius J s.card) hpos
  have hv : ∀ q ∈ moduli (gram R s).det.natAbs (radius J s.card),
      q.Prime ∧ q ≤ 2^b ∧ (entryResidue x y l q).val = (entryResidue x y l q).val :=
    fun q hq => ⟨moduli_prime _ _ q hq, hb q hq, rfl⟩
  have hk : (moduli (gram R s).det.natAbs (radius J s.card)).prod <
      2 ^ (b * (moduli (gram R s).det.natAbs (radius J s.card)).length + 1) :=
    (Radix.product_fits b _ hb).trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  exact Radix.recover_spec b _ _ _ _ _ hco hv hsize hk

omit [Fintype K] [DecidableEq K] in
/-- One entry of the stored table is reconstructed within `23ℓ² + 25ℓ + 1`
cubes of the word rate at any magnitude: its steps at the width `b·ℓ+1` are
`(2b+3)` products and at most `23(b+1)²` columns at the magnitude `ℓ+1`, and
a cube holds a product and `(b+1)²` columns. -/
theorem tableEntryColumns_le (b k ℓ : ℕ) :
    tableEntryColumns b ℓ ≤ (23 * ℓ * ℓ + 25 * ℓ + 1) * perCube b k := by
  have hK : b * ℓ + 1 ≤ (b + 1) * (ℓ + 1) := by
    ring_nf
    omega
  have hP : (2*b+3) * productCost b ≤ perCube b k := by
    simp only [perCube, productCost, cellCost]
    nlinarith
  have hQ : (b+1)^2 ≤ perCube b k := by
    rcases Nat.eq_zero_or_pos b with h0 | hb
    · subst b
      simp [perCube, productCost, cellCost]
    · have h4 : b + 1 ≤ (2*b+1) * b := by nlinarith
      have h5 : (2*b+1) * productCost b = 4 * ((2*b+1) * b) * (b+1) := by
        unfold productCost
        ring
      have h6 : (b+1) * (b+1) ≤ (2*b+1) * productCost b := by
        rw [h5]
        calc (b+1) * (b+1) ≤ ((2*b+1) * b) * (b+1) := Nat.mul_le_mul_right _ h4
          _ ≤ (4 * ((2*b+1) * b)) * (b+1) :=
              Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))
      have h7 : (2*b+1) * productCost b ≤ perCube b k := by
        simp only [perCube, cellCost]
        omega
      rw [Nat.pow_two]
      exact h6.trans h7
  have hb2 : (b+1)^2 = (b+1) * (b+1) := Nat.pow_two _
  have hQ' : (b+1) * (ℓ+1) ≤ perCube b k * (ℓ+1) :=
    Nat.mul_le_mul_right (ℓ+1)
      ((show b + 1 ≤ (b+1) * (b+1) by nlinarith).trans (by rw [← hb2]; exact hQ))
  have hfee : Radix.fee b (b * ℓ + 1) ≤
      23 * (b+1)^2 * (ℓ+1) + (2*b+3) * productCost b := by
    have e : Radix.fee b (b * ℓ + 1) = 12*(b+1)*(b*ℓ+1) + 4*(b+1) +
        (2*b+2) * productCost b + 4*(b*ℓ+1)*b + 3*(b*ℓ+1) := by
      simp only [Radix.fee, Radix.digitCost, WordSieve.addCost]
      ring
    rw [e]
    have s1 : 12*(b+1)*(b*ℓ+1) + 3*(b*ℓ+1) + 4*(b*ℓ+1)*b ≤ 19*(b+1)^2*(ℓ+1) := by
      calc 12*(b+1)*(b*ℓ+1) + 3*(b*ℓ+1) + 4*(b*ℓ+1)*b = (b*ℓ+1) * (12*(b+1) + 3 + 4*b) := by
            ring
        _ ≤ (b*ℓ+1) * (19*(b+1)) := Nat.mul_le_mul_left _ (by ring_nf; omega)
        _ ≤ ((b+1)*(ℓ+1)) * (19*(b+1)) := Nat.mul_le_mul_right _ hK
        _ = 19*(b+1)^2*(ℓ+1) := by ring
    have s2 : 4*(b+1) ≤ 4*(b+1)^2*(ℓ+1) := by
      have h : (b+1) * 1 * 1 ≤ (b+1) * (b+1) * (ℓ+1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left (b+1) (Nat.succ_le_succ (Nat.zero_le b)))
          (Nat.succ_le_succ (Nat.zero_le ℓ))
      rw [Nat.pow_two]
      simpa only [Nat.mul_one, mul_assoc] using Nat.mul_le_mul_left 4 h
    have s3 : (2*b+2) * productCost b ≤ (2*b+3) * productCost b := Nat.mul_le_mul_right _ (by omega)
    have e2 : 19*(b+1)^2*(ℓ+1) + 4*(b+1)^2*(ℓ+1) = 23*(b+1)^2*(ℓ+1) := by ring
    omega
  unfold tableEntryColumns
  calc ℓ * Radix.fee b (b * ℓ + 1) + (b * ℓ + 1)
      ≤ ℓ * (23 * (b+1)^2 * (ℓ+1) + (2*b+3) * productCost b) + (b+1) * (ℓ+1) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hfee) hK
    _ = (23*ℓ) * ((b+1)^2 * (ℓ+1)) + ℓ * ((2*b+3) * productCost b) + 1 * ((b+1) * (ℓ+1)) := by
        ring
    _ ≤ (23*ℓ) * (perCube b k * (ℓ+1)) + ℓ * perCube b k + 1 * (perCube b k * (ℓ+1)) := by
        refine Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left (23*ℓ)
          (Nat.mul_le_mul_right (ℓ+1) hQ)) (Nat.mul_le_mul_left ℓ hP)) ?_
        exact Nat.mul_le_mul_left 1 hQ'
    _ = (23 * ℓ * ℓ + 25 * ℓ + 1) * perCube b k := by ring

omit [Fintype K] [DecidableEq K] in
/-- The reconstruction of the stored table of a basis from the fed words, once
per basis, stays within the CRT price times the word rate of the plan of
`|I|+1`. -/
theorem projectWords_tables_le (R : I → Finset J) (s : Finset I) :
    ((projectWords R s).tableColumns : ℝ) ≤
      crtPrice J (Fintype.card I) s.card *
        gramRate (planWidth (Fintype.card I + 1)) (limit J) := by
  have hmono : (moduli (gram R s).det.natAbs (radius J s.card)).length ≤
      (moduli 1 (radius J s.card)).length := by
    rcases Nat.eq_zero_or_pos (gram R s).det.natAbs with h0 | hpos
    · rw [h0, moduli_zero]
      simp
    · rw [reconstruction_length hpos]
  have hmono' : 23 * (moduli (gram R s).det.natAbs (radius J s.card)).length *
        (moduli (gram R s).det.natAbs (radius J s.card)).length +
      25 * (moduli (gram R s).det.natAbs (radius J s.card)).length + 1 ≤
      23 * (moduli 1 (radius J s.card)).length * (moduli 1 (radius J s.card)).length +
        25 * (moduli 1 (radius J s.card)).length + 1 :=
    Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left 23 hmono) hmono)
      (Nat.mul_le_mul_left _ hmono)) le_rfl
  have hle := (tableEntryColumns_le (wordWidth (planWidth (Fintype.card I + 1)) (limit J))
    (Nat.clog 2 (limit J+1)) (moduli (gram R s).det.natAbs (radius J s.card)).length).trans
    (Nat.mul_le_mul_right _ hmono')
  have h1 := (tableWords_cost (wordWidth (planWidth (Fintype.card I + 1)) (limit J)) R s
    (projectWords R s).residues).trans_le (Nat.mul_le_mul_left _ hle)
  simp only [projectWords] at h1 ⊢
  refine (Nat.cast_le.mpr h1).trans_eq ?_
  unfold crtPrice gramRate
  push_cast
  ring

/-- The addresses and the control of the reconstruction of the stored table of
a basis of size `d` with `a` rows: per entry, three accesses per
characteristic of the reconstruction list and the write of the entry, each at
an address of `α` bits and one control step. -/
def crtAddressPrice (J : Type) [Fintype J] (a d α : ℕ) : ℝ :=
  ((a * d * ((α + 1) * (3 * (moduli 1 (radius J d)).length + 1)) : ℕ) : ℝ)

theorem crtAddressPrice_nonneg (J : Type) [Fintype J] (a d α : ℕ) :
    0 ≤ crtAddressPrice J a d α := Nat.cast_nonneg _

/-- With the layout of its accesses the reconstruction of the stored table of a
basis from the fed words, once per basis, stays within twice the CRT price
times the word rate of the plan of `|I|+1` and the addresses and control of its
accesses. -/
theorem projectWords_tables_laid_le (α : ℕ) (R : I → Finset J) (s : Finset I) :
    ((tableWordsLaid (wordWidth (planWidth (Fintype.card I + 1)) (limit J)) α R s
        (projectWords R s).residues).2 : ℝ) ≤
      2 * (crtPrice J (Fintype.card I) s.card *
          gramRate (planWidth (Fintype.card I + 1)) (limit J)) +
        crtAddressPrice J (Fintype.card I) s.card α := by
  have hmono : (moduli (gram R s).det.natAbs (radius J s.card)).length ≤
      (moduli 1 (radius J s.card)).length := by
    rcases Nat.eq_zero_or_pos (gram R s).det.natAbs with h0 | hpos
    · rw [h0, moduli_zero]
      simp
    · rw [(moduli_spec _ (radius J s.card) hpos).1, (moduli_spec 1 _ Nat.one_pos).1]
  have hle := tableWordsLaid_le (wordWidth (planWidth (Fintype.card I + 1)) (limit J)) α R s
    (projectWords R s).residues
  have haddr : Fintype.card I * s.card *
      ((α + 1) * (3 * (moduli (gram R s).det.natAbs (radius J s.card)).length + 1)) ≤
      Fintype.card I * s.card *
        ((α + 1) * (3 * (moduli 1 (radius J s.card)).length + 1)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have htab : ((tableWords (wordWidth (planWidth (Fintype.card I + 1)) (limit J)) R s
      (projectWords R s).residues).2 : ℝ) ≤
      crtPrice J (Fintype.card I) s.card *
        gramRate (planWidth (Fintype.card I + 1)) (limit J) := by
    have h := projectWords_tables_le (J := J) R s
    simpa only [projectWords] using h
  calc ((tableWordsLaid (wordWidth (planWidth (Fintype.card I + 1)) (limit J)) α R s
          (projectWords R s).residues).2 : ℝ)
      ≤ ((2 * (tableWords (wordWidth (planWidth (Fintype.card I + 1)) (limit J)) R s
            (projectWords R s).residues).2 +
          Fintype.card I * s.card *
            ((α + 1) * (3 * (moduli 1 (radius J s.card)).length + 1)) : ℕ) : ℝ) :=
        Nat.cast_le.mpr (hle.trans (Nat.add_le_add_left haddr _))
    _ ≤ 2 * (crtPrice J (Fintype.card I) s.card *
          gramRate (planWidth (Fintype.card I + 1)) (limit J)) +
        crtAddressPrice J (Fintype.card I) s.card α := by
        unfold crtAddressPrice
        push_cast
        exact add_le_add (by linarith [htab]) le_rfl

omit [Fintype K] [DecidableEq K] in
/-- The tile products of the projection at every reconstruction characteristic
stay within the abstract projection price at the schoolbook exponent times the
word rate of the plan of `|I|+1`. -/
theorem projectWords_feeds_le (R : I → Finset J) (s : Finset I) :
    ((projectWords R s).feedColumns : ℝ) ≤
      projectionPrice J (Fintype.card I) s.card 3 *
        gramRate (planWidth (Fintype.card I + 1)) (limit J) := by
  obtain ⟨hf, _⟩ := projectWords_sums R s
  rcases Nat.eq_zero_or_pos (gram R s).det.natAbs with h0 | hpos
  · rw [h0, moduli_zero] at hf
    have hz : (projectWords R s).feedColumns = 0 := Nat.le_zero.mp (hf.trans_eq (by simp))
    rw [hz, Nat.cast_zero]
    exact mul_nonneg (projectionPrice_nonneg _ _ _ _) (by positivity)
  · rcases Nat.eq_zero_or_pos s.card with h0 | h0
    · have hz : (projectWords R s).feedColumns = 0 := by
        rw [h0] at hf
        exact Nat.le_zero.mp (hf.trans_eq (by simp))
      have hp : projectionPrice J (Fintype.card I) 0 3 = 0 := by simp [projectionPrice]
      rw [hz, h0, hp]
      simp
    · have e3 : (3 : ℝ) = ((3 : ℕ) : ℝ) := rfl
      have htle : tiled (Fintype.card I : ℝ) (s.card : ℝ) (s.card : ℝ) 3 =
          ((Nat.ceil ((Fintype.card I : ℝ)/s.card) * s.card ^ 3 : ℕ) : ℝ) := by
        unfold tiled blocks
        rw [div_self (by exact_mod_cast h0.ne'), Nat.ceil_one, mul_one, e3, Real.rpow_natCast,
          Nat.cast_mul, Nat.cast_pow]
      have hcub := cubes_cover (Fintype.card I) s.card h0
      have hg : ((perCube (wordWidth (planWidth (Fintype.card I + 1)) (limit J)) (Nat.clog 2 (limit J+1)) : ℕ) : ℝ) =
          gramRate (planWidth (Fintype.card I + 1)) (limit J) := rfl
      refine (Nat.cast_le.mpr hf).trans ?_
      rw [reconstruction_length hpos, ← hg]
      unfold projectionPrice
      split
      · next h => exact absurd h (by omega)
      · rw [htle]
        have hnn : 0 ≤ ((perCube (wordWidth (planWidth (Fintype.card I + 1)) (limit J)) (Nat.clog 2 (limit J+1)) : ℕ) : ℝ) :=
          Nat.cast_nonneg _
        have e1 : (((moduli 1 (radius J s.card)).length *
          (Fintype.card I * s.card * s.card * perCube (wordWidth (planWidth (Fintype.card I + 1)) (limit J)) (Nat.clog 2 (limit J+1)) : ℕ) : ℕ) : ℝ) =
            ((moduli 1 (radius J s.card)).length : ℝ) *
              (((Fintype.card I * s.card * s.card : ℕ) : ℝ) *
                ((perCube (wordWidth (planWidth (Fintype.card I + 1)) (limit J)) (Nat.clog 2 (limit J+1)) : ℕ) : ℝ)) := by
          push_cast
          ring
        rw [e1]
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr hcub) hnn) (by positivity)).trans ?_
        ring_nf
        exact le_refl _

omit [Fintype K] [DecidableEq K] in
/-- The adjugates at every reconstruction characteristic, the adjugate charge
of the basis, stay within the adjugate price times the word rate of the plan
of `|I|+1`. -/
theorem projectWords_adjugates_le (R : I → Finset J) (s : Finset I) :
    ((projectWords R s).adjugateColumns : ℝ) ≤
      adjugatePrice J s.card * gramRate (planWidth (Fintype.card I + 1)) (limit J) := by
  obtain ⟨_, ha⟩ := projectWords_sums R s
  rcases Nat.eq_zero_or_pos (gram R s).det.natAbs with h0 | hpos
  · rw [h0, moduli_zero] at ha
    have hz : (projectWords R s).adjugateColumns = 0 := Nat.le_zero.mp (ha.trans_eq (by simp))
    rw [hz, Nat.cast_zero]
    exact mul_nonneg (adjugatePrice_nonneg _ _) (by positivity)
  · have hg : ((perCube (wordWidth (planWidth (Fintype.card I + 1)) (limit J)) (Nat.clog 2 (limit J+1)) : ℕ) : ℝ) =
          gramRate (planWidth (Fintype.card I + 1)) (limit J) := rfl
    refine (Nat.cast_le.mpr ha).trans ?_
    rw [reconstruction_length hpos, ← hg]
    have e1 : (((moduli 1 (radius J s.card)).length *
      (9 * s.card^3 * perCube (wordWidth (planWidth (Fintype.card I + 1)) (limit J)) (Nat.clog 2 (limit J+1)) : ℕ) : ℕ) : ℝ) =
        ((moduli 1 (radius J s.card)).length : ℝ) *
          (9 * ((s.card^3 : ℕ) : ℝ) * ((perCube (wordWidth (planWidth (Fintype.card I + 1)) (limit J)) (Nat.clog 2 (limit J+1)) : ℕ) : ℝ)) := by
      push_cast
      ring
    rw [e1]
    unfold adjugatePrice
    push_cast
    ring_nf
    exact le_refl _

omit [Fintype K] [DecidableEq K] in
/-- The columns of the projection in words, the tile products, the adjugates
and the reconstruction of the stored table, stay within the abstract
projection price, the adjugate price and the CRT price at the schoolbook
exponent times the word rate of the plan of `|I|+1`. -/
theorem projectWords_le (R : I → Finset J) (s : Finset I) :
    ((projectWords R s).columns : ℝ) ≤
      (projectionPrice J (Fintype.card I) s.card 3 + adjugatePrice J s.card +
        crtPrice J (Fintype.card I) s.card) *
        gramRate (planWidth (Fintype.card I + 1)) (limit J) := by
  have h1 := projectWords_feeds_le R s
  have h2 := projectWords_adjugates_le R s
  have h3 := projectWords_tables_le R s
  show (((projectWords R s).feedColumns + (projectWords R s).adjugateColumns +
    (projectWords R s).tableColumns : ℕ) : ℝ) ≤ _
  rw [Nat.cast_add, Nat.cast_add]
  exact (add_le_add (add_le_add h1 h2) h3).trans_eq (by ring)

/-! ### The value of the projection in words -/

omit [Fintype K] [DecidableEq K] in
/-- The projection in words of the plan of a factor, reconstructed by the
signed CRT at the radius of the basis over its reconstruction
characteristics, the primes avoiding the determinant of the Gram matrix. -/
def wordTable (R : I → Finset J) (o : Order I) : Matrix I (plan R o).ids ℤ :=
  Matrix.of fun x y =>
    reconstruct (gram R (plan R o).ids).det.natAbs (Int.natAbs_pos.mpr (plan_det R o))
      (radius J (plan R o).ids.card) (entryResidue x y (projectWords R (plan R o).ids).residues)

omit [Fintype K] [DecidableEq K] in
/-- The fed words of the projection in words of the plan of a factor,
reconstructed by the signed CRT at the radius of the basis, are the integer
numerator of the projection: the word-level analogue of `table_eq`. The basis
is that of a plan, so its Gram determinant is nonzero (`plan_det`), and the
reconstruction characteristics are exactly the primes of the pairs. -/
theorem wordTable_eq (R : I → Finset J) (o : Order I) :
    wordTable R o = numerator R (plan R o).ids := by
  have hd : (gram R (plan R o).ids).det ≠ 0 := plan_det R o
  have hpos : 0 < (gram R (plan R o).ids).det.natAbs := Int.natAbs_pos.mpr hd
  obtain ⟨_, hco, hp, hsize⟩ := moduli_spec _ (radius J (plan R o).ids.card) hpos
  ext x y
  simp only [wordTable, Matrix.of_apply]
  unfold reconstruct
  refine signedCRT_exact _ _ (fun p hp' => (hp p hp').1.ne_zero) _ hsize _ _
    (numerator_bound R (plan R o).ids x y) ?_
  intro p hp'
  apply entryResidue_eq x y _ p (numerator R (plan R o).ids x y)
    (projectWords_exists R (plan R o).ids p hp')
  intro q hq hqp
  have h := projectWords_residue R (plan R o).ids x y q hq
  rw [hqp] at h
  exact h

omit [Fintype K] [DecidableEq K] in
/-- The stored integer projection of the plan of a factor is the signed CRT of
the fed words of its projection in words. -/
theorem wordTable_table (R : I → Finset J) (o : Order I) :
    wordTable R o = table R (plan R o).ids :=
  (wordTable_eq R o).trans (table_eq _ _).symm

omit [Fintype K] [DecidableEq K] in
/-- The stored table of the plan of a factor reconstructed from the fed words
of its projection, at a word width that holds its reconstruction primes, is
the stored integer table. -/
theorem tableWords_val (b : ℕ) (R : I → Finset J) (o : Order I)
    (hb : ∀ q ∈ moduli (gram R (plan R o).ids).det.natAbs
      (radius J (plan R o).ids.card), q ≤ 2^b) :
    (tableWords b R (plan R o).ids (projectWords R (plan R o).ids).residues).1 =
      numerator R (plan R o).ids := by
  ext x y
  have hpos : 0 < (gram R (plan R o).ids).det.natAbs := Int.natAbs_pos.mpr (plan_det R o)
  have h := entryTable_value b R (plan R o).ids (projectWords R (plan R o).ids).residues x y hpos hb
  simp only [tableWords, Matrix.of_apply]
  rw [h]
  have e1 : signedCRT (moduli (gram R (plan R o).ids).det.natAbs (radius J (plan R o).ids.card))
      (moduli_spec _ _ hpos).2.1 (radius J (plan R o).ids.card)
      (entryResidue x y (projectWords R (plan R o).ids).residues) = wordTable R o x y := rfl
  rw [e1]
  exact congrArg (fun M : Matrix I (plan R o).ids ℤ => M x y) (wordTable_eq R o)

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
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (bill_nonneg R w (plan R o))
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) (projectionPrice_nonneg J _ _ _))
    (adjugatePrice_nonneg J _)) (crtPrice_nonneg J _ _)

/-- The basis of one factor and the columns of its word plan: the eliminations
of all merges and the tile products of the projection with its adjugates at
every characteristic. The Gram entries of the plan are not part of it. -/
def factorWords (R : I → Finset J) (o : Order I) : Finset I × ℕ :=
  let t := wordTree (limit J) (overlap R) (depth o) o.vertices
  (t.1, t.2 + (projectWords R t.1).columns)

/-- The word plan returns the basis of the abstract plan, and its columns stay
within the probe-free factor price at the schoolbook exponent, the adjugates
and the reconstruction included, times `gramRate` of the plan of `|I|+1`. -/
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
      (projectWords R (wordTree (limit J) (overlap R) (depth o) o.vertices).1).columns := rfl
  rw [e, he]
  push_cast
  refine (add_le_add h1 hp).trans ?_
  simp only [factorElim, plan, add_mul]
  have hcrt : (0:ℝ) ≤ crtPrice J (Fintype.card I) (plan R o).ids.card *
      gramRate (planWidth (Fintype.card I + 1)) (limit J) :=
    mul_nonneg (crtPrice_nonneg _ _ _) (by positivity)
  linarith

/-- The word plan of one factor by its parts: the eliminations of its merges,
the tile products of its projection, the adjugate of its basis at every
reconstruction characteristic and the reconstruction of its stored table from
the fed words. -/
theorem factorWords_columns (R : I → Finset J) (o : Order I) :
    (factorWords R o).2 = (wordTree (limit J) (overlap R) (depth o) o.vertices).2 +
      (projectWords R (plan R o).ids).feedColumns + (projectWords R (plan R o).ids).adjugateColumns +
      (projectWords R (plan R o).ids).tableColumns := by
  have he := (tree_elim_price R (depth o) o.vertices).1
  simp only [factorWords, WordProjection.columns, plan]
  rw [he]
  ring

/-- The tile products of the projection of one factor stay within the abstract
projection price at the schoolbook exponent times `gramRate` of the plan of
`|I|+1`. -/
theorem factorWords_feeds_le (R : I → Finset J) (o : Order I) :
    ((projectWords R (plan R o).ids).feedColumns : ℝ) ≤
      projectionPrice J (Fintype.card I) (plan R o).ids.card 3 *
        gramRate (planWidth (Fintype.card I + 1)) (limit J) :=
  projectWords_feeds_le R _

/-- The adjugates of the basis of one factor, once per factor, stay within the
adjugate price times `gramRate` of the plan of `|I|+1`. -/
theorem factorWords_adjugates_le (R : I → Finset J) (o : Order I) :
    ((projectWords R (plan R o).ids).adjugateColumns : ℝ) ≤
      adjugatePrice J (plan R o).ids.card *
        gramRate (planWidth (Fintype.card I + 1)) (limit J) :=
  projectWords_adjugates_le R _

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The word columns of the plan of one directed cut, without its Gram
entries. -/
def cutWords (N : V → List V) (s t : Finset V) : ℕ :=
  (factorWords (support N s t) (listing s)).2

/-- The stored integer projection of one directed cut of a host is the signed
CRT of the fed words of its projection in words. -/
theorem cutWordTable_eq (N : V → List V) (s t : Finset V) :
    Bits.wordTable (support N s t) (listing s) =
      table (support N s t) (plan (support N s t) (listing s)).ids :=
  Bits.wordTable_table _ _

/-- The word columns of one directed cut: the eliminations of its merges, the
tile products of its projection at every reconstruction characteristic, the
adjugate of its basis at every reconstruction characteristic and the
reconstruction of its stored table from the fed words, charged once for the
cut. -/
theorem cutWords_columns (N : V → List V) (s t : Finset V) :
    cutWords N s t = (wordTree (limit V) (overlap (support N s t)) (depth (listing s))
        (listing s).vertices).2 +
      (projectWords (support N s t) ((plan (support N s t) (listing s)).ids)).feedColumns +
      (projectWords (support N s t) ((plan (support N s t) (listing s)).ids)).adjugateColumns +
      (projectWords (support N s t) ((plan (support N s t) (listing s)).ids)).tableColumns :=
  factorWords_columns _ _

/-- The stored integer projection of one directed cut, reconstructed from the
fed words of its projection in words at the word width of the plan of its
source shore. -/
theorem cutTableWords (N : V → List V) (s t : Finset V) :
    (Bits.tableWords (Bits.wordWidth (Bits.planWidth (s.card + 1)) (limit V))
      (support N s t) (plan (support N s t) (listing s)).ids
      (Bits.projectWords (support N s t) (plan (support N s t) (listing s)).ids).residues).1 =
      table (support N s t) (plan (support N s t) (listing s)).ids := by
  have hb : ∀ q ∈ moduli
      (gram (support N s t) (plan (support N s t) (listing s)).ids).det.natAbs
      (radius V (plan (support N s t) (listing s)).ids.card),
      q ≤ 2 ^ Bits.wordWidth (Bits.planWidth (s.card + 1)) (limit V) := by
    intro q hq
    simpa only [Fintype.card_coe] using
      Bits.prime_fits_det (Fintype.card ↥s + 1) (limit V)
      (radius V (plan (support N s t) (listing s)).ids.card)
      (gram (support N s t) (plan (support N s t) (listing s)).ids).det.natAbs q
      (Bits.radius_det_le (support N s t) (plan (support N s t) (listing s)).ids).1
      (Bits.radius_det_le (support N s t) (plan (support N s t) (listing s)).ids).2 hq
  exact (Bits.tableWords_val (Bits.wordWidth (Bits.planWidth (s.card + 1)) (limit V))
    (support N s t) (listing s) hb).trans (table_eq _ _).symm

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

/-- The plans of both orientations at every split. -/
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

/-! Numerator reconstruction with a determinant-independent prime list. -/
namespace DyadicRank.Bits
open Sparse Finset
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def uniformStep (b p : ℕ) (g : Matrix J J ℕ × ℕ)
    (applyWords : Matrix J J ℕ → Matrix I J ℕ × ℕ) :=
  let a := uniformAdjW b p g.1
  let u := applyWords a.1
  (u.1,g.2+a.2+u.2)

def uniformFeed (b k p : ℕ) (R : I → Finset J) (s : Finset I) : Matrix I s ℕ × ℕ :=
  if hp : p.Prime then
    uniformStep b p (gramWords b k p hp R s) (feed b k p R s)
  else (0,0)

theorem uniformFeed_spec (b p : ℕ) (hp : p.Prime) (hb : p ≤ 2^b)
    (R : I → Finset J) (s : Finset I) :
    let k := Nat.clog 2 (limit J+1)
    let u := uniformFeed b k p R s
    (∀ x y, (u.1 x y : ZMod p) = (numerator R s x y : ZMod p)) ∧
    u.2 ≤ s.card*s.card*(4*(b+1)*k) + (b+22*s.card^3*perCube b k) +
      Fintype.card I * (s.card*(4*(b+1)*k) + s.card*(s.card*macCost b)) := by
  let k := Nat.clog 2 (limit J+1)
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨hg,hc⟩ := gramWords_spec b k hp hb R s (gram_lt R s)
  obtain ⟨ha,hd⟩ := uniformAdjW_spec b k hb (Gram.reduce p (gram R s))
  rw [Fintype.card_coe] at hd
  unfold k at hg hc hd
  simp only [uniformFeed,uniformStep,dite_eq_left hp,hg,hc,ha,feed_columns]
  exact ⟨feed_numerator b k p hp hb R s (cross_lt R s),
    Nat.add_le_add (Nat.add_le_add le_rfl hd) le_rfl⟩

def allFeeds (b : ℕ) (R : I → Finset J) (s : Finset I) :=
  (moduli 1 (radius J s.card)).map fun p =>
    (p,(uniformFeed b (Nat.clog 2 (limit J+1)) p R s).1)

def recoverAny (b : ℕ) (B : ℕ) {s : Finset I} (l : List (ℕ × Matrix I s ℕ))
    (x : I) (y : s) :=
  let qs := moduli 1 B
  Radix.recover b (b*qs.length+1) B (fun p => (entryResidue x y l p).val) qs

theorem recoverAny_spec (R : I → Finset J) (s : Finset I) (x : I) (y : s) :
    let b := wordWidth (s.card+1) (limit J)
    let B := radius J s.card
    recoverAny b B (allFeeds b R s) x y =
      (numerator R s x y,tableEntryColumns b (moduli 1 B).length) := by
  let b := wordWidth (s.card+1) (limit J)
  let B := radius J s.card
  let qs := moduli 1 B
  obtain ⟨_,co,hp,hs⟩ := moduli_spec 1 B Nat.one_pos
  have hb (p : ℕ) (h : p ∈ qs) : p ≤ 2^b :=
    prime_fits_of _ _ _ _ (radius_le J s.card) h
  let u := entryResidue x y (allFeeds b R s)
  have hu (p : ℕ) (h : p ∈ qs) : u p = (numerator R s x y : ZMod p) := by
    apply entryResidue_eq
    · exact ⟨_, List.mem_map.mpr ⟨p,h,rfl⟩⟩
    · intro q hq he
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      change j = p at he
      subst j
      exact (uniformFeed_spec b p (hp p h).1 (hb p h) R s).1 x y
  have hk := (Radix.product_fits b qs hb).trans_lt
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _))
  have hr := Radix.recover_spec b _ B u (fun p => (u p).val) qs co
    (fun p h => ⟨(hp p h).1,hb p h,rfl⟩) hs hk
  rw [signedCRT_exact qs co (fun p h => (hp p h).1.ne_zero) B hs u _
    (numerator_bound R s x y) hu] at hr
  exact hr

end DyadicRank.Bits
