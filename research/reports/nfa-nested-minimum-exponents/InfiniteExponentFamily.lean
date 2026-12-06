import AutomatonExponentStep
import DilationGlobalBound

namespace InfiniteExponentFamily
open Matrix FiniteCountingProducts AutomatonExponentStep NfaDilationPowers
open scoped Matrix BigOperators

abbrev Alphabet : ℕ → Type
  | 0 => Unit
  | k+1 => Option (Alphabet k)

abbrev States : ℕ → Type
  | 0 => Fin 3
  | k+1 => OrdinaryDilation.States (States k)

instance finiteAlphabet (k : ℕ) : Fintype (Alphabet k) := by
  induction k with
  | zero => change Fintype Unit; infer_instance
  | succ k ih =>
    change Fintype (Option (Alphabet k))
    letI := ih
    infer_instance

instance finiteStates (k : ℕ) : Fintype (States k) := by
  induction k with
  | zero => change Fintype (Fin 3); infer_instance
  | succ k ih =>
    change Fintype (OrdinaryDilation.States (States k))
    letI := ih
    infer_instance

instance decStates (k : ℕ) : DecidableEq (States k) := by
  induction k with
  | zero => change DecidableEq (Fin 3); infer_instance
  | succ k ih =>
    change DecidableEq (OrdinaryDilation.States (States k))
    letI := ih
    infer_instance

def unaryStep : Counts (Fin 3) := !![1,1,0;0,1,1;0,0,1]

def step : (k : ℕ) → Alphabet k → Counts (States k)
  | 0 => fun _ => unaryStep
  | k+1 => OrdinaryDilation.scoreStep (step k)

def initial : (k : ℕ) → Finset (States k)
  | 0 => ({0} : Finset (Fin 3))
  | k+1 => OrdinaryDilation.inputs (initial k)

def final : (k : ℕ) → Finset (States k)
  | 0 => ({2} : Finset (Fin 3))
  | k+1 => OrdinaryDilation.outputs (final k)

def runCount (k : ℕ) (w : List (Alphabet k)) : ℕ :=
  total (word (step k) w) (initial k) (final k)

theorem recursion (k : ℕ) (w : List (Alphabet (k+1))) :
    runCount (k+1) w = OrdinaryDilation.score (step k) (initial k) (final k) w := rfl

def basePower (n : ℕ) : Counts (Fin 3) := !![1,n,n.choose 2;0,1,n;0,0,1]

theorem unary_power (n : ℕ) : unaryStep^n=basePower n := by
  induction n with
  | zero =>
    ext i j
    fin_cases i  <;> fin_cases j  <;> decide
  | succ n ih =>
    rw [pow_succ,ih]
    ext i j
    fin_cases i  <;> fin_cases j  <;>
      simp [basePower,unaryStep,Matrix.mul_apply,Fin.sum_univ_succ, Nat.choose_succ_succ]  <;>
      omega

theorem initial_count (w : List (Alphabet 0)) :
    runCount 0 w=w.length.choose 2 := by
  have he : word (step 0) w = unaryStep^w.length := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      rw [word_cons,ih,List.length_cons,pow_succ']
      rfl
  rw [runCount,he,unary_power]
  simp [total,initial,final,basePower]

private theorem choose_sq (n : ℕ) (h : 2  ≤  n) : n^2  ≤  4*n.choose 2 := by
  by_cases e : n=2
  · subst n; decide
  have hn : 3  ≤  n := by omega
  let p := n*(n-1)
  have hmod := Nat.mod_lt p (show 0 < (2:ℕ) by decide)
  have ht := Nat.div_add_mod p 2
  have hh : p=n*(n-1) := rfl
  have hf : n*(n-1)+n=n*n := by
    rw [← Nat.mul_succ]
    congr 1
    omega
  have hneg : 0  ≤  (n-3)*(n-1) := Nat.zero_le _
  have hfact : (n-3)*(n-1)+4*n = n*n+3 := by
    have h₁ : (n-3)+3=n := by omega
    have h₂ : (n-1)+1=n := by omega
    nlinarith [congrArg (fun t : ℕ=>t*(n-1)) h₁]
  rw [Nat.choose_two_right]
  change n^2  ≤  4*(p/2)
  nlinarith

private theorem base_grade : Grade (runCount 0) 2 := by
  refine ⟨2,1/4,1,by norm_num,by norm_num,?_⟩
  intro n hn
  constructor
  · let w : List (Alphabet 0) := List.replicate n ()
    have hw : w.length=n := List.length_replicate
    refine ⟨w,hw,?_,?_⟩
    · rw [initial_count,hw]; exact Nat.choose_pos hn
    · have h : n.choose 2  ≤  n^2 := by
        rw [Nat.choose_two_right,pow_two]
        exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      rw [initial_count,hw,Real.rpow_two,one_mul]
      exact_mod_cast h
  · intro w hw _
    rw [initial_count,hw,Real.rpow_two]
    have h : (n:ℝ)^2  ≤  4*(n.choose 2:ℝ) := by exact_mod_cast choose_sq n hn
    linarith

theorem exponent_gt_one (k : ℕ) : 1  <  dilationExponent k := by
  have h : (1:ℝ) < 2^(k+1) := one_lt_pow₀ (by norm_num) (by omega)
  unfold dilationExponent
  apply (lt_div_iff₀ (by linarith : 0 < (2:ℝ)^(k+1)-1)).2
  linarith

/-- The infinite rational family for actual ordinary automata over
recursively finite alphabets. Binary recoding is separate. -/
theorem all_grades (k : ℕ) : Grade (runCount k) (dilationExponent k) := by
  induction k with
  | zero => simpa only [exponent_initial] using base_grade
  | succ k ih =>
    rw [← exponent_step k]
    have H := AutomatonExponentStep.step (step k) (initial k) (final k) (exponent_gt_one k) ih
    have he : runCount (k+1) = OrdinaryDilation.score (step k) (initial k) (final k) := funext (recursion k)
    rw [he]
    exact H

theorem ordinary (k : ℕ) : ∀ a i j, step k a i j  ≤  1 := by
  induction k with
  | zero =>
    intro a i j
    fin_cases i  <;> fin_cases j  <;> simp [step,unaryStep]
  | succ k ih => exact OrdinaryDilation.ordinary (step k) ih

theorem all_quadratic (k : ℕ) (w : List (Alphabet k)) :
    runCount k w  ≤  (k+1)*(w.length+1)^2 := by
  induction k with
  | zero =>
    rw [initial_count]
    simp only [Nat.zero_add,Nat.one_mul,Nat.choose_two_right]
    refine (Nat.div_le_self _ _).trans ?_
    rw [pow_two]
    exact Nat.mul_le_mul (Nat.le_succ _) ((Nat.sub_le _ _).trans (Nat.le_succ _))
  | succ k ih =>
    rw [recursion]
    exact DilationGlobalBound.score_bounded (step k) (initial k) (final k) (k+1) ih w

#print axioms all_grades
#print axioms ordinary
#print axioms all_quadratic
end InfiniteExponentFamily
