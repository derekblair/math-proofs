import HasseSampling

/-! A primitive-recursive coefficient times a quadratic polynomial
bounds the total charged stages, summed over all core orders and
all interpolation points. The certificate is for the algebraic
schedule and leaves the cost of implementing a stage separate. -/
namespace HasseCounting
open HasseVertexCoverFPT CoMoMParameterDegree

noncomputable def fixedJob {V : Type} [DecidableEq V] [Fintype V] [PartialOrder V]
    [DecidableLT V] (c : List V) : Job :=
  let N := census (typeOf c)
  let b := sampled (allows c) N
  ⟨b.value * ∏ t, ((N t).factorial : ℚ), b.stages⟩

noncomputable def algorithm (I : Input) : Job :=
  let j := fun c : ↥(orders (chosen I)) => fixedJob c.val
  ⟨∑ c, (j c).value,∑ c, (j c).stages⟩

theorem algorithm_exact (I : Input) : (algorithm I).value = count I := by
  rw [← answer_exact]
  simp only [algorithm,answer,orderedSolve,fixedJob,fixedSolve,labeledSolve,sampled_value]

def rate (k : ℕ) :=
  ((2*k+1)^(2*k))*sampleFactor (types (2*k)) (4*k+2)

theorem algorithm_stages {I : Input} {k : ℕ} (h : hasCoverAtMost I k) :
    (algorithm I).stages ≤ rate k*(I.n+1)^2 := by
  let b := sampleFactor (types (2*k)) (4*k+2)
  have small (c : ↥(orders (chosen I))) :
      (fixedJob c.val).stages ≤ b*(I.n+1)^2 := by
    obtain ⟨rows,cols,degree⟩ := input_dimensions h c
    have u := sampled_stages cols rows (allows c.val) (census (typeOf c.val))
    rw [degree] at u
    exact u
  have m : (orders (chosen I)).card ≤ (2*k+1)^(2*k) :=
    (order_size h).trans ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by omega) _))
  change (∑ c : ↥(orders (chosen I)), (fixedJob c.val).stages) ≤ _
  calc
    _ ≤ ∑ _c : ↥(orders (chosen I)), b*(I.n+1)^2 := Finset.sum_le_sum fun c _ => small c
    _ = (orders (chosen I)).card*(b*(I.n+1)^2) := by simp
    _ ≤ _ := by rw [rate,Nat.mul_assoc]; exact Nat.mul_le_mul_right _ m

theorem plus {f g : ℕ → ℕ} (h : Nat.Primrec f) (j : Nat.Primrec g) :
    Nat.Primrec fun x => f x+g x :=
  (Nat.Primrec.add.comp (h.pair j)).of_eq fun _ => by simp [Nat.unpaired]

theorem times {f g : ℕ → ℕ} (h : Nat.Primrec f) (j : Nat.Primrec g) :
    Nat.Primrec fun x => f x*g x :=
  (Nat.Primrec.mul.comp (h.pair j)).of_eq fun _ => by simp [Nat.unpaired]

theorem power {f g : ℕ → ℕ} (h : Nat.Primrec f) (j : Nat.Primrec g) :
    Nat.Primrec fun x => f x^g x :=
  (Nat.Primrec.pow.comp (h.pair j)).of_eq fun _ => by simp [Nat.unpaired]

theorem rate_primitive : Nat.Primrec rate := by
  have c := Nat.Primrec.const
  have x := Nat.Primrec.id
  have h := times (c 2) x
  have a := plus h (c 1)
  have r := plus h (times a a)
  have m := plus (times (c 4) x) (c 2)
  have d := times (times (power (c 2) r) (power (c 2) m)) (times (plus m (c 1)) m)
  have g := plus (c 1) (times r d)
  have w := times m (power (c 2) (plus r m))
  have t := power (plus w (c 2)) r
  exact times (power a h) (plus g (times g (plus (plus t g) (c 1))))

theorem counting_stages :
    Nat.Primrec rate ∧ ∀ (I : Input) (k : ℕ), hasCoverAtMost I k →
      (algorithm I).value = (count I : ℚ) ∧
      (algorithm I).stages ≤ rate k*((encodeInput I).length+1)^2 := by
  refine ⟨rate_primitive,fun I k h => ⟨algorithm_exact I,(algorithm_stages h).trans ?_⟩⟩
  rw [input_length]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

end HasseCounting
