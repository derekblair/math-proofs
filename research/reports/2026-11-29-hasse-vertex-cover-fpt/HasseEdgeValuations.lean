import HasseEdgeBits

/-! Count factors of two on a whole interval. Every paired determinant
has degree at most five. A common factor of two contributes once at
every point. Otherwise separate the even and odd arguments. On each
child all nonconstant coefficients are even, so an odd constant term
finishes that entire child. -/
namespace HasseCounting.Stack.Minor.Dyadic
set_option maxHeartbeats 1800000

/-- Clipping also assigns a finite depth to zero. -/
def depth : ℕ → ℤ → ℕ
  | 0, _ => 0
  | k+1, x => if x % 2 = 0 then 1 + depth k (x / 2) else 0

theorem depth_neg (k : ℕ) (x : ℤ) : depth k (-x) = depth k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [depth]
    by_cases h : x % 2 = 0
    · rw [ite_eq_left (by omega : (-x) % 2 = 0), ite_eq_left h, show (-x) / 2 = -(x / 2) by omega, ih]
    · rw [ite_eq_right (by omega : (-x) % 2 ≠ 0), ite_eq_right h]

theorem depth_double (k : ℕ) (x : ℤ) : depth (k+1) (2*x) = 1 + depth k x := by
  rw [depth, ite_eq_left (by omega : 2*x % 2 = 0), show 2*x / 2 = x by omega]

structure Poly where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ
  c5 : ℤ

def eval (p : Poly) (t : ℕ) : ℤ :=
  p.c0 + (t : ℤ) * (p.c1 + t * (p.c2 + t * (p.c3 + t * (p.c4 + t * p.c5))))

private def shift (p : Poly) : Poly :=
  ⟨p.c0+p.c1+p.c2+p.c3+p.c4+p.c5, p.c1+2*p.c2+3*p.c3+4*p.c4+5*p.c5,
   p.c2+3*p.c3+6*p.c4+10*p.c5, p.c3+4*p.c4+10*p.c5, p.c4+5*p.c5, p.c5⟩

private def dilate (p : Poly) : Poly :=
  ⟨p.c0, 2*p.c1, 4*p.c2, 8*p.c3, 16*p.c4, 32*p.c5⟩

private theorem eval_shift (p : Poly) (i : ℕ) : eval (shift p) i = eval p (i+1) := by
  simp only [eval, shift, Nat.cast_add, Nat.cast_one]
  ring

private theorem eval_dilate (p : Poly) (i : ℕ) : eval (dilate p) i = eval p (2*i) := by
  simp only [eval, dilate, Nat.cast_mul, Nat.cast_ofNat]
  ring

private abbrev common (p : Poly) : Prop :=
  p.c0 % 2 = 0 ∧ p.c1 % 2 = 0 ∧ p.c2 % 2 = 0 ∧
  p.c3 % 2 = 0 ∧ p.c4 % 2 = 0 ∧ p.c5 % 2 = 0

private def halve (p : Poly) : Poly :=
  ⟨p.c0/2, p.c1/2, p.c2/2, p.c3/2, p.c4/2, p.c5/2⟩

private theorem eval_halve {p : Poly} (h : common p) (i : ℕ) :
    eval p i = 2 * eval (halve p) i := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  have twice (x : ℤ) (hx : x % 2 = 0) : x = 2 * (x / 2) := by omega
  conv_lhs =>
    unfold eval
    rw [twice _ a, twice _ b, twice _ c, twice _ d, twice _ e, twice _ f]
  simp only [eval, halve]
  ring

private theorem parity (n : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ Finset.range n, f i) =
      (∑ i ∈ Finset.range ((n+1)/2), f (2*i)) + ∑ i ∈ Finset.range (n/2), f (2*i+1) := by
  have even (m : ℕ) : (∑ i ∈ Finset.range (2*m), f i) =
      (∑ i ∈ Finset.range m, f (2*i)) + ∑ i ∈ Finset.range m, f (2*i+1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2*(m+1) = 2*m+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        ih, Finset.sum_range_succ, Finset.sum_range_succ]
      omega
  let m := n/2
  rcases (show n = 2*m ∨ n = 2*m+1 by unfold m; omega) with h|h
  · rw [h, even, show (2*m+1)/2 = m by omega, show 2*m/2 = m by omega]
  · rw [h, Finset.sum_range_succ, even, show (2*m+1+1)/2 = m+1 by omega,
      show (2*m+1)/2 = m by omega, Finset.sum_range_succ]
    omega

private def direct (k n : ℕ) (p : Poly) := ∑ i ∈ Finset.range n, depth k (eval p i)

private theorem peel (k n : ℕ) {p : Poly} (h : common p) :
    direct (k+1) n p = n + direct k n (halve p) := by
  simp only [direct, eval_halve h, depth_double, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

private theorem branch (k n : ℕ) (p : Poly) :
    (if p.c0 % 2 = 0 then direct (k+1) n (dilate p) else 0) =
      ∑ i ∈ Finset.range n, depth (k+1) (eval p (2*i)) := by
  split
  · simp only [direct, eval_dilate]
  · rename_i odd
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    have nz : eval p (2*i) % 2 ≠ 0 := by
      simp only [eval, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
      omega
    rw [depth, ite_eq_right nz]

/-- Fuel bounds the recursion only. Exhaustion evaluates the exact sum
on the remaining interval. A singleton needs just the constant term. -/
private def subtotal : ℕ → ℕ → ℕ → Poly → ℕ
  | 0, k, n, p => direct k n p
  | Nat.succ _, 0, _, _ => 0
  | q+1, k+1, n, p =>
    if n ≤ 1 then n * depth (k+1) p.c0
    else if common p then n + subtotal q k n (halve p)
    else
      (if p.c0 % 2 = 0 then subtotal q (k+1) ((n+1)/2) (dilate p) else 0) +
      (if (shift p).c0 % 2 = 0 then subtotal q (k+1) (n/2) (dilate (shift p)) else 0)

private theorem subtotal_eq (q k n : ℕ) (p : Poly) : subtotal q k n p = direct k n p := by
  induction q generalizing k n p with
  | zero => rfl
  | succ q ih =>
    cases k with
    | zero => simp [subtotal, direct, depth]
    | succ k =>
      rw [subtotal]
      split
      · rename_i small
        rcases (show n = 0 ∨ n = 1 by omega) with rfl|rfl <;> simp [direct, eval]
      split
      · rename_i h
        rw [ih, peel k n h]
      simp only [ih, branch]
      rw [direct, parity n]
      simp only [eval_shift]

/-- Paired valuations on the common retained interval, including both ends. -/
def fast (p : Poly) : ℕ := subtotal 160 318 60555267 (shift (shift p))

theorem fast_eq (p : Poly) :
    fast p = ∑ i ∈ Finset.range 60555267, depth 318 (eval p (i+2)) := by
  rw [fast, subtotal_eq, direct]
  simp only [eval_shift, Nat.add_assoc, one_add_one_eq_two]

end HasseCounting.Stack.Minor.Dyadic
