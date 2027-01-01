import MathProofs.DyadicRank.WordInverse

/-! The adjugate of the reduced Gram matrix on words at a good characteristic.
The Gram entries are reduced to words, their determinant is the determinant
on words, the inverse is the Gauss–Jordan inverse, and the adjugate is the
determinant times the inverse. This closes the adjugates at every
characteristic coprime to the determinant of the Gram matrix, and the primes
of such a reconstruction list fit the word width of twice the size.
A separate row-replacement construction handles every prime, including
singular reductions, with a fifth-degree bound. -/
noncomputable section
namespace DyadicRank.Bits
open Matrix Finset
variable {I J : Type} [Fintype I] [DecidableEq I]

section Adjugate
variable {n : Type} [Fintype n] [DecidableEq n] {K : Type} [Field K]

/-- Over a field, the adjugate of a nonsingular matrix is the determinant
times the inverse. -/
theorem adjugate_eq_det_smul_inv (A : Matrix n n K) (hA : A.det ≠ 0) :
    A.adjugate = A.det • A⁻¹ := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, smul_smul, mul_inv_cancel₀ hA, one_smul]

end Adjugate

/-- The width parameter of the reconstruction characteristics of a factor:
the primes coprime to the determinant of a Gram matrix bounded by the cap at
size `n` fit the word width of `2n`. -/
def planWidth (n : ℕ) : ℕ := 2 * n

theorem searchLimit_mono {a b : ℕ} (h : a ≤ b) : searchLimit a ≤ searchLimit b := by
  unfold searchLimit
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.add_le_add_right h 1))
    (Nat.add_le_add_right (Nat.clog_mono_right 2 (Nat.add_le_add_right h 1)) 1)

/-- A singular Gram matrix has no reconstruction characteristics. -/
theorem moduli_zero (B : ℕ) : moduli 0 B = [] := by
  unfold DyadicRank.moduli DyadicRank.primes DyadicRank.pool
  simp

/-- Every characteristic of a modulus list is prime, whatever the denominator. -/
theorem moduli_prime (D B p : ℕ) (hp : p ∈ moduli D B) : p.Prime := by
  rcases Nat.eq_zero_or_pos D with h0 | hpos
  · rw [h0, moduli_zero] at hp
    exact absurd hp List.not_mem_nil
  · exact ((moduli_spec D B hpos).2.2.1 p hp).1

/-- Every prime of a reconstruction list avoiding a determinant bounded by the
cap at size `n` fits the word width of `planWidth n`. -/
theorem prime_fits_det (n W B D p : ℕ) (hB : B ≤ Gram.cap n W) (hD : D ≤ Gram.cap n W)
    (hp : p ∈ moduli D B) : p ≤ 2^(wordWidth (planWidth n) W) := by
  have hcap : 2 * B + 1 ≤ 2 ^ (Nat.clog 2 (Gram.cap n W) + 2) := by
    have hle : Gram.cap n W ≤ 2 ^ Nat.clog 2 (Gram.cap n W) :=
      Nat.le_pow_clog (by decide : 1 < 2) _
    have hpow : 1 ≤ 2 ^ Nat.clog 2 (Gram.cap n W) := Nat.one_le_two_pow
    have e : 2 ^ (Nat.clog 2 (Gram.cap n W) + 2) = 4 * 2 ^ Nat.clog 2 (Gram.cap n W) := by
      rw [show Nat.clog 2 (Gram.cap n W) + 2 = (Nat.clog 2 (Gram.cap n W) + 1) + 1 by omega,
        pow_succ, pow_succ]
      ring
    rw [e]
    have h2 : 2 * B + 1 ≤ 2 * Gram.cap n W + 1 := by omega
    omega
  have hc2 : Nat.clog 2 (2 * B + 1) ≤ Nat.clog 2 (Gram.cap n W) + 2 :=
    Nat.clog_le_of_le_pow hcap
  have hc1 : Nat.clog 2 (Gram.cap n W) ≤ (Nat.clog 2 n + Nat.clog 2 W) * n := Gram.cap_bits n W
  have hc3 : Nat.clog 2 D ≤ (Nat.clog 2 n + Nat.clog 2 W) * n :=
    (Nat.clog_mono_right 2 hD).trans hc1
  have hc2' : Nat.clog 2 (2 * B + 1) ≤ (Nat.clog 2 n + Nat.clog 2 W) * n + 2 := by omega
  have hn : Nat.clog 2 n ≤ Nat.clog 2 (planWidth n) := by
    exact Nat.clog_mono_right 2 (by unfold planWidth; omega)
  have hL : (Nat.clog 2 n + Nat.clog 2 W) + 2 ≤ Sparse.logs (planWidth n) W := by
    unfold Sparse.logs
    exact Nat.add_le_add_right (Nat.add_le_add_right hn _) _
  have hkey : (planWidth n + 1) * ((Nat.clog 2 n + Nat.clog 2 W) + 2) ≤
      (planWidth n + 1) * Sparse.logs (planWidth n) W :=
    Nat.mul_le_mul_left _ hL
  have he : (planWidth n + 1) * ((Nat.clog 2 n + Nat.clog 2 W) + 2) =
      2 * ((Nat.clog 2 n + Nat.clog 2 W) * n) + ((Nat.clog 2 n + Nat.clog 2 W) + 4 * n + 2) := by
    unfold planWidth
    ring
  have key : Nat.clog 2 (2 * B + 1) + Nat.clog 2 D ≤
      (planWidth n + 1) * Sparse.logs (planWidth n) W := by
    rw [he] at hkey
    omega
  refine (prime_bound D (Nat.clog 2 (2 * B + 1)) p hp).trans ?_
  exact (searchLimit_mono key).trans (Nat.le_pow_clog (by decide : 1 < 2) _)

variable [Fintype J] [DecidableEq J]

omit [Fintype I] [DecidableEq I] in
/-- Every Gram entry of a basis fits the magnitude bits of the overlaps. -/
theorem gram_lt (R : I → Finset J) (s : Finset I) (x y : s) :
    (Sparse.gram R s x y).natAbs < 2 ^ Nat.clog 2 (Sparse.limit J+1) := by
  have hb' := Sparse.gram_bound R s x y
  rw [Int.abs_eq_natAbs] at hb'
  exact (Nat.lt_succ_of_le (Int.ofNat_le.mp hb')).trans_le (Nat.le_pow_clog (by decide : 1 < 2) _)

/-- Reduce a stored integer block, counting one reduction per position. -/
def blockWords (b k p : ℕ) (M : Matrix I J ℤ) : Matrix I J ℕ × ℕ :=
  let z := fun i j => reduce b p k (M i j)
  (Matrix.of fun i j => (z i j).1, ∑ i, ∑ j, (z i j).2)

/-- The Gram entries of a basis reduced to words, with the columns of the
reductions. -/
def gramWords (b k p : ℕ) (hpr : p.Prime) (R : I → Finset J) (s : Finset I) :
    Matrix s s ℕ × ℕ :=
  letI : Fact p.Prime := ⟨hpr⟩
  blockWords b k p (Sparse.gram R s)

omit [Fintype I] [Fintype J] in
/-- The reduced Gram entries are the words of the reduced Gram matrix, and
their columns are `4(b+1)k` per entry. -/
theorem gramWords_spec (b k : ℕ) (hpr : p.Prime) (hb : p ≤ 2^b) (R : I → Finset J)
    (s : Finset I)
    (hk : ∀ x y : s, (Sparse.gram R s x y).natAbs < 2^k) :
    (gramWords b k p hpr R s).1 = words (Gram.reduce p (Sparse.gram R s)) ∧
      (gramWords b k p hpr R s).2 = s.card * s.card * (4*(b+1)*k) := by
  have : Fact p.Prime := ⟨hpr⟩
  have he (x y : s) : reduce b p k (Sparse.gram R s x y) =
      (((Sparse.gram R s x y : ZMod p)).val, 4*(b+1)*k) :=
    reduce_spec b hb _ _ (hk x y)
  constructor
  · ext x y
    simp only [gramWords, blockWords, Matrix.of_apply, he, words, Matrix.map_apply]
    rfl
  · simp only [gramWords, blockWords, he, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
    ring

/-- The columns of the adjugate on words at a basis of size `d`: the reduced
Gram entries, the determinant, the inverse and the scaling by the determinant. -/
def adjugateCost (b k d : ℕ) : ℕ :=
  d * d * (4*(b+1)*k) + detCost b d + invertCost b d + d * d * productCost b

/-- The determinant on words of the reduced Gram matrix. -/
def gramDetWords (b k p : ℕ) (hpr : p.Prime) (R : I → Finset J) (s : Finset I) : ℕ × ℕ :=
  letI : Fact p.Prime := ⟨hpr⟩
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  detW b p s.card ((gramWords b k p hpr R s).1.submatrix e e)

omit [Fintype I] [Fintype J] in
/-- The determinant on words is the determinant of the reduced Gram matrix,
within the determinant cost. -/
theorem gramDetWords_spec (b k : ℕ) (hpr : p.Prime) (hb : p ≤ 2^b) (R : I → Finset J)
    (s : Finset I) (hk : ∀ x y : s, (Sparse.gram R s x y).natAbs < 2^k) :
    (gramDetWords b k p hpr R s).1 = ZMod.val (Gram.reduce p (Sparse.gram R s)).det ∧
      (gramDetWords b k p hpr R s).2 ≤ detCost b s.card := by
  have : Fact p.Prime := ⟨hpr⟩
  have hg := (gramWords_spec b k hpr hb R s hk).1
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  have h := detW_spec b hb s.card ((Gram.reduce p (Sparse.gram R s)).submatrix e e)
  rw [show words ((Gram.reduce p (Sparse.gram R s)).submatrix e e) =
      (words (Gram.reduce p (Sparse.gram R s))).submatrix e e from rfl, ← hg,
    Matrix.det_submatrix_equiv_self e] at h
  simpa only [gramDetWords] using h

/-- The inverse on words of the reduced Gram matrix. -/
def gramInvWords (b k p : ℕ) (hpr : p.Prime) (R : I → Finset J) (s : Finset I) :
    Matrix s s ℕ × ℕ :=
  letI : Fact p.Prime := ⟨hpr⟩
  invert b p (gramWords b k p hpr R s).1

omit [Fintype I] [Fintype J] in
/-- The inverse on words is the inverse of the reduced Gram matrix at a
characteristic coprime to its determinant, within the inverse cost. -/
theorem gramInvWords_spec (b k : ℕ) (hpr : p.Prime) (hb : p ≤ 2^b) (R : I → Finset J)
    (s : Finset I)
    (hk : ∀ x y : s, (Sparse.gram R s x y).natAbs < 2^k)
    (hD : p.Coprime (Sparse.gram R s).det.natAbs) :
    (gramInvWords b k p hpr R s).1 = words (Gram.reduce p (Sparse.gram R s))⁻¹ ∧
      (gramInvWords b k p hpr R s).2 ≤ invertCost b s.card := by
  have : Fact p.Prime := ⟨hpr⟩
  have hg := (gramWords_spec b k hpr hb R s hk).1
  have hA : (Gram.reduce p (Sparse.gram R s)).det ≠ 0 := Gram.good_det _ _ hpr hD
  have h := invert_val b hb _ hA
  rw [← hg] at h
  refine ⟨h, ?_⟩
  simpa only [gramInvWords, Fintype.card_coe] using invert_cost b p (gramWords b k p hpr R s).1

/-- A matrix of words scaled by a word, with the columns of its products. -/
def scaleWords (b p : ℕ) (q : ℕ) {n : Type} [Fintype n] (W : Matrix n n ℕ) :
    Matrix n n ℕ × ℕ :=
  (Matrix.of fun x y => (times b p q b (W x y)).1, ∑ x, ∑ y, (times b p q b (W x y)).2)

omit [Fintype J] in
/-- The scaling of the words of the inverse by the determinant word is the
words of the scaled inverse, in one product per entry. -/
theorem scaleWords_spec (b : ℕ) (hpr : p.Prime) (h : p ≤ 2^b) (t : ZMod p) {n : Type}
    [Fintype n]
    [DecidableEq n] (A : Matrix n n (ZMod p)) :
    (scaleWords b p t.val (words A)).1 = words (t • A) ∧
      (scaleWords b p t.val (words A)).2 = Fintype.card n * (Fintype.card n * productCost b) := by
  have : Fact p.Prime := ⟨hpr⟩
  constructor
  · ext x y
    simp only [scaleWords, Matrix.of_apply, words_apply, Matrix.smul_apply, smul_eq_mul]
    exact congrArg Prod.fst (times_spec b h _ _)
  · simp only [scaleWords, times_cost, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Nat.cast_id, productCost]

/-- The adjugate of the reduced Gram matrix at a characteristic coprime to the
determinant: the Gram entries reduced to words, their determinant, their
inverse, and the scaling of the inverse by the determinant, with the columns
of every part. -/
def adjugateWords (b k p : ℕ) (hpr : p.Prime) (R : I → Finset J) (s : Finset I) :
    Matrix s s ℕ × ℕ :=
  letI : Fact p.Prime := ⟨hpr⟩
  let t := gramDetWords b k p hpr R s
  let r := gramInvWords b k p hpr R s
  let S := scaleWords b p t.1 r.1
  (S.1, (gramWords b k p hpr R s).2 + t.2 + r.2 + S.2)

omit [Fintype I] [Fintype J] in
/-- The adjugate on words is the adjugate of the reduced Gram matrix, and its
columns stay within the adjugate cost. -/
theorem adjugateWords_spec (b k : ℕ) (hpr : p.Prime) (hb : p ≤ 2^b) (R : I → Finset J)
    (s : Finset I)
    (hk : ∀ x y : s, (Sparse.gram R s x y).natAbs < 2^k)
    (hD : p.Coprime (Sparse.gram R s).det.natAbs) :
    (adjugateWords b k p hpr R s).1 = words ((Gram.reduce p (Sparse.gram R s)).adjugate) ∧
      (adjugateWords b k p hpr R s).2 ≤ adjugateCost b k s.card := by
  have : Fact p.Prime := ⟨hpr⟩
  have hg := gramWords_spec b k hpr hb R s hk
  have ht := gramDetWords_spec b k hpr hb R s hk
  have hr := gramInvWords_spec b k hpr hb R s hk hD
  have hA : (Gram.reduce p (Sparse.gram R s)).det ≠ 0 := Gram.good_det _ _ hpr hD
  have hs := scaleWords_spec b hpr hb (Gram.reduce p (Sparse.gram R s)).det
    (Gram.reduce p (Sparse.gram R s))⁻¹
  rw [← ht.1, ← hr.1] at hs
  constructor
  · simp only [adjugateWords, hs.1]
    rw [adjugate_eq_det_smul_inv _ hA]
  · simp only [adjugateWords]
    rw [Fintype.card_coe] at hs
    calc (gramWords b k p hpr R s).2 + (gramDetWords b k p hpr R s).2 +
          (gramInvWords b k p hpr R s).2 +
          (scaleWords b p (gramDetWords b k p hpr R s).1 (gramInvWords b k p hpr R s).1).2
        ≤ s.card * s.card * (4*(b+1)*k) + detCost b s.card + invertCost b s.card +
          (s.card * (s.card * productCost b)) := by omega
      _ = adjugateCost b k s.card := by
            unfold adjugateCost
            ring

/-- The adjugate cost stays within nine cubes of the word rate. -/
theorem adjugateCost_le (b k d : ℕ) : adjugateCost b k d ≤ 9 * d^3 * perCube b k := by
  rcases Nat.eq_zero_or_pos d with h0 | hd
  · subst h0
    simp [adjugateCost, detCost, invertCost]
  · have hdd : d * d ≤ d ^ 3 := by
      have h := Nat.pow_le_pow_right hd (show 2 ≤ 3 by decide)
      simpa only [pow_two] using h
    have h1 : d * d * (4*(b+1)*k) ≤ d^3 * perCube b k :=
      (Nat.mul_le_mul_right _ hdd).trans (Nat.mul_le_mul_left _ (by
        unfold perCube
        omega))
    have h2 : d * d * productCost b ≤ d^3 * perCube b k :=
      (Nat.mul_le_mul_right _ hdd).trans (Nat.mul_le_mul_left _ (productCost_le_perCube b k))
    have h3 := detCost_le b k d
    have h4 := invertCost_le b k d
    unfold adjugateCost
    calc d * d * (4*(b+1)*k) + detCost b d + invertCost b d + d * d * productCost b
        ≤ d^3 * perCube b k + (3 * d^3 * perCube b k) + (4 * d^3 * perCube b k) +
          d^3 * perCube b k := by omega
      _ = 9 * d^3 * perCube b k := by ring

/-- Entry (i,j) via the determinant after replacing row j by the i-th unit row. -/
def cofactorW (b p : ℕ) (W : Matrix I I ℕ) (i j : I) : ℕ × ℕ :=
  let e := (Fintype.equivFin I).symm
  detW b p (Fintype.card I) ((W.updateRow j (Pi.single i 1)).submatrix e e)

theorem cofactorW_spec (b : ℕ) (hp : p.Prime) (hb : p ≤ 2^b) (A : Matrix I I (ZMod p))
    (i j : I) :
    (cofactorW b p (words A) i j).1 = (A.adjugate i j).val ∧
    (cofactorW b p (words A) i j).2 ≤ detCost b (Fintype.card I) := by
  have : Fact p.Prime := ⟨hp⟩
  let e := (Fintype.equivFin I).symm
  let B := A.updateRow j (Pi.single i 1)
  have hw : words B = (words A).updateRow j (Pi.single i 1) := by
    ext x y
    by_cases h : x = j <;> by_cases g : y = i <;>
      simp [B, words_apply, Matrix.updateRow_apply, ZMod.val_one'' hp.ne_one, h, g]
  have ht := detW_spec b hb _ (B.submatrix e e)
  rw [show words (B.submatrix e e) = (words B).submatrix e e from rfl,
    hw, Matrix.det_submatrix_equiv_self e] at ht
  rw [Matrix.adjugate_apply]
  exact ht

/-- All entries, with the sum of the actual determinant charges. -/
def cofactorWords (b p : ℕ) (W : Matrix I I ℕ) : Matrix I I ℕ × ℕ :=
  (Matrix.of fun i j => (cofactorW b p W i j).1, ∑ i, ∑ j, (cofactorW b p W i j).2)

theorem cofactorWords_spec (b : ℕ) (hp : p.Prime) (hb : p ≤ 2^b) (A : Matrix I I (ZMod p)) :
    (cofactorWords b p (words A)).1 = words A.adjugate ∧
    (cofactorWords b p (words A)).2 ≤ (Fintype.card I)^2 * detCost b (Fintype.card I) := by
  constructor
  · ext i j
    exact (cofactorW_spec b hp hb A i j).1
  · refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      (cofactorW_spec b hp hb A i j).2).trans ?_
    simp [pow_two, mul_assoc]

/-- Reduce the Gram matrix once. No determinant exclusion is needed. -/
def gramCofactorWords (b k p : ℕ) (hp : p.Prime) (R : I → Finset J) (s : Finset I) :
    Matrix s s ℕ × ℕ :=
  let g := gramWords b k p hp R s
  let c := cofactorWords b p g.1
  (c.1, g.2 + c.2)

omit [Fintype I] [Fintype J] in
theorem gramCofactorWords_spec (b k : ℕ) (hp : p.Prime) (hb : p ≤ 2^b)
    (R : I → Finset J) (s : Finset I)
    (hk : ∀ x y : s, (Sparse.gram R s x y).natAbs < 2^k) :
    (gramCofactorWords b k p hp R s).1 = words (Gram.reduce p (Sparse.gram R s)).adjugate ∧
    (gramCofactorWords b k p hp R s).2 ≤ 4 * s.card^5 * perCube b k := by
  obtain ⟨hv, hc⟩ := gramWords_spec b k hp hb R s hk
  obtain ⟨ha, ht⟩ := cofactorWords_spec b hp hb (Gram.reduce p (Sparse.gram R s))
  simp only [gramCofactorWords, hv, hc, ha, true_and]
  rw [Fintype.card_coe] at ht
  have hd : s.card * s.card ≤ s.card^5 := by
    cases s.card with
    | zero => simp
    | succ d => rw [← pow_two]; exact Nat.pow_le_pow_right (Nat.succ_pos d) (by decide)
  have hr : 4*(b+1)*k ≤ perCube b k := by unfold perCube; omega
  refine (Nat.add_le_add (Nat.mul_le_mul hd hr)
    (ht.trans (Nat.mul_le_mul_left _ (detCost_le b k s.card)))).trans ?_
  exact le_of_eq (by ring)

end DyadicRank.Bits
