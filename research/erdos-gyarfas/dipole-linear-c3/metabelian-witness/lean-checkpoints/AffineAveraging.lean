prelude
import Init.Omega
import Init.Data.Int.Pow
import Init.RCases
import Init.ByCases
import DyadicPeriods

namespace AffineTwo
universe u
variable {M : Type u}

/-- A commutative additive monoid. The odd-multiple inverse is supplied
separately; in a finite abelian 2-group multiplication by an odd integer
is invertible. No finiteness hypothesis is used in the averaging lemma. -/
structure AddOps (M : Type u) where
  add : M → M → M
  zero : M
  assoc : ∀ a b c, add (add a b) c = add a (add b c)
  comm : ∀ a b, add a b = add b a
  leftZero : ∀ a, add zero a = a
  rightZero : ∀ a, add a zero = a
  cancelRight : ∀ u v w, add u w = add v w → u = v

variable (A : AddOps M)

def mul : Nat → M → M
  | 0, _ => A.zero
  | n+1, x => A.add (mul n x) x

def sum : Nat → (Nat → M) → M
  | 0, _ => A.zero
  | n+1, f => A.add (sum n f) (f n)

def iter (f : M → M) : Nat → M → M
  | 0, x => x
  | n+1, x => f (iter f n x)

theorem interchange (u v w z : M) :
    A.add (A.add u v) (A.add w z) = A.add (A.add u w) (A.add v z) := by
  rw [A.assoc, ← A.assoc v w z, A.comm v w, A.assoc w v z, ← A.assoc u w _]

theorem mul_add (n : Nat) (x y : M) :
    mul A n (A.add x y) = A.add (mul A n x) (mul A n y) := by
  induction n with
  | zero => exact (A.leftZero _).symm
  | succ n ih =>
    simp only [mul, ih]
    exact interchange A _ _ _ _

structure Linear (A : AddOps M) where
  toFun : M → M
  mapZero : toFun A.zero = A.zero
  mapAdd : ∀ x y, toFun (A.add x y) = A.add (toFun x) (toFun y)

def affine (L : Linear A) (a : M) (x : M) : M := A.add (L.toFun x) a

theorem mul_linear (L : Linear A) (n : Nat) (x : M) :
    mul A n (L.toFun x) = L.toFun (mul A n x) := by
  induction n with
  | zero => exact L.mapZero.symm
  | succ n ih => simp only [mul, ih, L.mapAdd]

theorem sum_affine (L : Linear A) (a : M) (n : Nat) (f : Nat → M) :
    sum A n (fun i => affine A L a (f i)) =
      A.add (L.toFun (sum A n f)) (mul A n a) := by
  induction n with
  | zero => simp only [sum, mul, L.mapZero, A.leftZero]
  | succ n ih =>
    simp only [sum, mul]
    rw [ih]
    simp only [affine, L.mapAdd]
    exact interchange A _ _ _ _

theorem sum_shift (n : Nat) (f : Nat → M) :
    A.add (sum A n (fun i => f (i+1))) (f 0) =
      A.add (sum A n f) (f n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sum]
    calc
      _ = A.add (A.add (sum A n (fun i => f (i+1))) (f 0)) (f (n+1)) := by
        rw [A.assoc, A.comm (f (n+1)) (f 0), ← A.assoc]
      _ = _ := by rw [ih]

/-- If an affine transformation has an odd closed orbit and multiplication
by that odd length is invertible, then its orbit average is a fixed point. -/
theorem affine_average (L : Linear A) (a x : M) (n : Nat)
    (inv : M → M) (left : ∀ z, inv (mul A n z) = z)
    (right : ∀ z, mul A n (inv z) = z)
    (closed : iter (affine A L a) n x = x) :
    ∃ y, affine A L a y = y := by
  let f := fun i => iter (affine A L a) i x
  let s := sum A n f
  let y := inv s
  refine ⟨y, ?_⟩
  have sh : sum A n (fun i => f (i+1)) = s := by
    have h := sum_shift A n f
    have h0 : f n = f 0 := closed
    rw [h0] at h
    exact A.cancelRight _ _ _ h
  have hh : mul A n (affine A L a y) = mul A n y := by
    calc
      _ = A.add (L.toFun s) (mul A n a) := by
        rw [affine, mul_add, mul_linear, right]
      _ = sum A n (fun i => affine A L a (f i)) := (sum_affine A L a n f).symm
      _ = sum A n (fun i => f (i+1)) := rfl
      _ = s := sh
      _ = mul A n y := (right s).symm
  exact (left _).symm.trans ((congrArg inv hh).trans (left _))

def linearId : Linear A where
  toFun := fun x => x
  mapZero := rfl
  mapAdd := fun _ _ => rfl

def linearComp (L K : Linear A) : Linear A where
  toFun := fun x => L.toFun (K.toFun x)
  mapZero := by rw [K.mapZero, L.mapZero]
  mapAdd := fun x y => by rw [K.mapAdd, L.mapAdd]

def linearPow (L : Linear A) : Nat → Linear A
  | 0 => linearId A
  | n+1 => linearComp A L (linearPow L n)

theorem iter_affine (L : Linear A) (a x : M) (n : Nat) :
    iter (affine A L a) n x =
      affine A (linearPow A L n) (iter (affine A L a) n A.zero) x := by
  induction n with
  | zero => exact (A.rightZero _).symm
  | succ n ih =>
    change affine A L a (iter (affine A L a) n x) =
      affine A (linearComp A L (linearPow A L n)) (affine A L a (iter (affine A L a) n A.zero)) x
    rw [ih]
    simp only [affine, linearComp, L.mapAdd, A.assoc]

theorem iter_add (f : M → M) (n m : Nat) (x : M) :
    iter f (n+m) x = iter f m (iter f n x) := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg f ih

theorem iter_block (f : M → M) (n d : Nat) (x : M) :
    iter (fun y => iter f d y) n x = iter f (n*d) x := by
  induction n with
  | zero => simp only [Nat.zero_mul, iter]
  | succ n ih =>
    change iter f d (iter (fun y => iter f d y) n x) = iter f ((n+1)*d) x
    rw [ih, Nat.succ_mul, iter_add]

/-- Given an exponent with odd part n for an affine permutation, averaging
the orbit under its dyadic power constructs a point fixed by that power.
The user supplies the odd-scalar inverse, not a fixed point. -/
theorem dyadic_return (L : Linear A) (a x : M) (k n : Nat)
    (inv : M → M) (left : ∀ z, inv (mul A n z) = z)
    (right : ∀ z, mul A n (inv z) = z)
    (closed : iter (affine A L a) (n * 2^k) x = x) :
    ∃ y, iter (affine A L a) (2^k) y = y := by
  let K := linearPow A L (2^k)
  let b := iter (affine A L a) (2^k) A.zero
  have he : (fun y => iter (affine A L a) (2^k) y) = affine A K b := by
    funext y
    exact iter_affine A L a y (2^k)
  have h : iter (affine A K b) n x = x := by
    rw [← he, iter_block]
    exact closed
  obtain ⟨y, hy⟩ := affine_average A K b x n inv left right h
  exact ⟨y, (iter_affine A L a y (2^k)).trans hy⟩

theorem iter_equiv (f : M → M) (n : Nat) (x : M) :
    iter f n x = DyadicLaps.iter f n x := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

theorem affine_exact_dyadic_period (L : Linear A) (a x : M) (k n : Nat)
    (inv : M → M) (left : ∀ z, inv (mul A n z) = z)
    (right : ∀ z, mul A n (inv z) = z)
    (closed : iter (affine A L a) (n * 2^k) x = x) :
    ∃ y j, iter (affine A L a) (2^j) y = y ∧
      ∀ s, 0 < s → s < 2^j → iter (affine A L a) s y ≠ y := by
  obtain ⟨y,hy⟩ := dyadic_return A L a x k n inv left right closed
  rw [iter_equiv] at hy
  obtain ⟨j,hj,hm⟩ := DyadicLaps.exact_dyadic_return (affine A L a) y k hy
  exact ⟨y,j,by simpa only [iter_equiv] using hj, by simpa only [iter_equiv] using hm⟩

theorem positive_decompose (d : Nat) (hd : 0 < d) :
    ∃ n k, n % 2 = 1 ∧ d = n * 2^k := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases h : d % 2 = 1
    · exact ⟨d,0,h,by simp⟩
    · have D := Nat.mod_add_div d 2
      have half : 0 < d/2 := by omega
      have less : d/2 < d := by omega
      obtain ⟨n,k,hn,he⟩ := ih (d/2) less half
      refine ⟨n,k+1,hn,?_⟩
      rw [Nat.pow_succ, ← Nat.mul_assoc, ← he]
      omega

/-- The odd-multiplication API supplies a two-sided inverse for every odd n.
A positive seed return is all that is needed beyond the affine data. -/
theorem from_positive_return (L : Linear A) (a x : M) (d : Nat) (hd : 0 < d)
    (invertOdd : ∀ n, n % 2 = 1 → ∃ inv : M → M,
      (∀ z, inv (mul A n z) = z) ∧ (∀ z, mul A n (inv z) = z))
    (closed : iter (affine A L a) d x = x) :
    ∃ y j, iter (affine A L a) (2^j) y = y ∧
      ∀ s, 0 < s → s < 2^j → iter (affine A L a) s y ≠ y := by
  obtain ⟨n,k,hn,he⟩ := positive_decompose d hd
  obtain ⟨inv, left, right⟩ := invertOdd n hn
  rw [he] at closed
  obtain ⟨y,j,hy,hj⟩ := affine_exact_dyadic_period A L a x k n inv left right closed
  exact ⟨y,j,hy,hj⟩

#print axioms positive_decompose
#print axioms from_positive_return
#print axioms affine_average
#print axioms dyadic_return
#print axioms affine_exact_dyadic_period
end AffineTwo
