import HasseInterpolationSize

/-! The final labeling products and sums, including arbitrary
partial sums over core orders, have a cubic bit budget with a
primitive-recursive parameter multiplier. -/
namespace HasseCounting
open HasseVertexCoverFPT CoMoMRecursiveGeneric CoMoMCoefficientGrowth

def coreBudget (k n : ℕ) :=
  (interpFactor (types (2*k)) (4*k+2) + types (2*k)) * (n+1)^3

theorem factorial_size {m n : ℕ} (h : m ≤ n) :
    Fraction (m.factorial : ℚ) ((n+1)^3) := by
  apply Fraction.nat
  have u : n*n ≤ (n+1)^3 := by
    rw [pow_succ,sq]
    exact (Nat.mul_le_mul (Nat.le_succ n) (Nat.le_succ n)).trans
      (Nat.le_mul_of_pos_right _ (by omega))
  refine (Nat.factorial_le h).trans ((Nat.factorial_le_pow _).trans ?_)
  refine (Nat.pow_le_pow_left Nat.lt_two_pow_self.le n).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) u

variable {I : Input} {k : ℕ}

theorem fixed_size (h : hasCoverAtMost I k) (c : ↥(orders (chosen I))) :
    Fraction (fixedJob c.val).value (coreBudget k I.n) := by
  obtain ⟨rows,cols,degree⟩ := input_dimensions h c
  let N := census (typeOf c.val)
  have p := sampled_size cols rows (allows c.val) N
  change populationDegree N = I.n at degree
  have q := p.mono (interp_bound _ _ _)
  rw [degree] at q
  unfold coreBudget
  rw [Nat.add_mul]
  refine q.mul ?_
  have b (t) (_ : t ∈ Finset.univ) : Fraction ((N t).factorial : ℚ) ((I.n+1)^3) := by
    apply factorial_size
    exact (Finset.single_le_sum (f := fun t => N t) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ t)).trans degree.le
  refine (Fraction.prod Finset.univ _ b).mono (Nat.mul_le_mul_right _ ?_)
  rwa [Finset.card_univ,cardAlphabet]

def reconstructionFactor (k : ℕ) :=
  (2*k+1)^(2*k)*(interpFactor (types (2*k)) (4*k+2) + types (2*k) + 1)

theorem partial_size (h : hasCoverAtMost I k) (s : Finset ↥(orders (chosen I))) :
    Fraction (∑ c ∈ s, (fixedJob c.val).value) (reconstructionFactor k*(I.n+1)^3) := by
  have e : s.card ≤ (2*k+1)^(2*k) := by
    apply (Finset.card_le_univ s).trans
    rw [Fintype.card_coe]
    exact (order_size h).trans ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by omega) _))
  refine (Fraction.sum s _ (fun c _ => fixed_size h c)).mono ?_
  unfold reconstructionFactor
  rw [Nat.mul_assoc _ _ ((I.n+1)^3),Nat.add_mul _ 1 ((I.n+1)^3),Nat.one_mul ((I.n+1)^3)]
  have g : 1 ≤ (I.n+1)^3 := Nat.succ_le_of_lt (by positivity)
  exact Nat.mul_le_mul e (Nat.add_le_add_left g _)

theorem reconstruction_primitive : Nat.Primrec reconstructionFactor := by
  have c := Nat.Primrec.const
  have x := Nat.Primrec.id
  have h := times (c 2) x
  have a := plus h (c 1)
  have r := plus h (times a a)
  have m := plus (times (c 4) x) (c 2)
  have d := times (times (power (c 2) r) (power (c 2) m)) (times (plus m (c 1)) m)
  have g := plus (c 1) (times r d)
  have i := times g (plus (plus bit_factor_primitive
    (times g (plus (plus (plus g g) (c 1)) g))) (c 1))
  exact times (power a h) (plus (plus i r) (c 1))

theorem reconstruction_size (h : hasCoverAtMost I k) :
    Fraction (algorithm I).value (reconstructionFactor k*(I.n+1)^3) :=
  partial_size h Finset.univ

end HasseCounting
