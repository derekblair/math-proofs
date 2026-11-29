import CoMoMActualLoop

set_option linter.unusedSectionVars false

namespace CoMoMRecursiveEvaluator

open CoMoMActualStep CoMoMActualLoop CoMoMSquareSystem VertexCoverMoments Finsupp MvPowerSeries
open scoped BigOperators

section WithOracle
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

/-- Same active loop, with actual smaller-alphabet computations supplied
as an oracle for the initial replicated array. -/
noncomputable def activeRunWith (D : K → Coord I → ℚ) (m : K → ℕ) (N : I → ℤ)
    (oracle : (K → ℕ) → (I →₀ ℤ) → ℚ) : ℕ → (Unknown I K → ℚ)
  | 0 => fun u => oracle (bump m u.1) (inactiveTarget N u.2.val)
  | s + 1 => exactArraySolve (inactiveD D) (fun k => (m k : ℚ))
      (activeRhs D m N s (activeRunWith D m N oracle s))

noncomputable def activeValueWith (D : K → Coord I → ℚ) (m : K → ℕ) (N : I → ℤ)
    (oracle : (K → ℕ) → (I →₀ ℤ) → ℚ) :
    ℕ → OffsetLE I (Fintype.card K) → ℚ
  | 0, a => oracle m (inactiveTarget N a.val)
  | s + 1, a => oldBase D m s (activeRunWith D m N oracle s) a

theorem activeRunWith_exact (D : K → Coord I → ℚ) (m : K → ℕ) (N : I → ℤ)
    (oracle : (K → ℕ) → (I →₀ ℤ) → ℚ)
    (ok : ∀ m', (∀ k, m' k ≠ 0) → ∀ n, oracle m' n = signedG (inactiveD D) m' n)
    (hm : ∀ k, m k ≠ 0)
    (minor : ∀ T : Finset I, T.Nonempty → T.card ≤ Fintype.card K →
       CoMoMIndexAdapter.LocalMinors (inactiveD D) T) (s : ℕ) :
    activeRunWith D m N oracle s = repArray D m N s := by
  induction s with
  | zero =>
    rw [activeRunWith, ← baseArray_exact]
    funext u
    apply ok
    intro k
    by_cases hk : k = u.1
    · subst k
      simp [bump]
    · simpa [bump, Function.update_of_ne hk] using hm k
  | succ s ih =>
    rw [activeRunWith, ih]
    exact solve_actual_step D m N s hm minor

theorem activeValueWith_exact (D : K → Coord I → ℚ) (m : K → ℕ) (N : I → ℤ)
    (oracle : (K → ℕ) → (I →₀ ℤ) → ℚ)
    (ok : ∀ m', (∀ k, m' k ≠ 0) → ∀ n, oracle m' n = signedG (inactiveD D) m' n)
    (hm : ∀ k, m k ≠ 0)
    (minor : ∀ T : Finset I, T.Nonempty → T.card ≤ Fintype.card K →
       CoMoMIndexAdapter.LocalMinors (inactiveD D) T)
    (s : ℕ) (a : OffsetLE I (Fintype.card K)) :
    activeValueWith D m N oracle s a = signedG D m (target N s a.val) := by
  cases s with
  | zero =>
    rw [activeValueWith, ok m hm]
    exact (signed_specialize_zero D m N a.val).symm
  | succ s =>
    rw [activeValueWith, activeRunWith_exact D m N oracle ok hm minor]
    exact oldBase_exact D m N s a

end WithOracle

/-- A nested alphabet is a type with exactly n coordinates, exposing the
last coordinate as the active Unit summand. -/
def Alphabet : ℕ → Type
  | 0 => Empty
  | n + 1 => Alphabet n ⊕ Unit

instance alphabetEq : (n : ℕ) → DecidableEq (Alphabet n)
  | 0 => show DecidableEq Empty from inferInstance
  | n + 1 => by
    letI := alphabetEq n
    change DecidableEq (Alphabet n ⊕ Unit)
    infer_instance

instance alphabetFinite : (n : ℕ) → Fintype (Alphabet n)
  | 0 => show Fintype Empty from inferInstance
  | n + 1 => by
    letI := alphabetFinite n
    change Fintype (Alphabet n ⊕ Unit)
    infer_instance

private theorem target_of_nonnegative_active {I : Type*} [Fintype I] [DecidableEq I]
    (p : Coord I →₀ ℤ) (hp : 0 ≤ p (active I)) :
    target (fun i => p (Sum.inl i)) (p (active I)).toNat (0 : I → ℕ) = p := by
  ext j
  cases j with
  | inl i => simp
  | inr u =>
    cases u
    rw [target_active _ _ _ (), Int.toNat_of_nonneg hp]
    rfl

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- Exact determinant hypotheses for the concrete inactive matrices at
each strictly smaller alphabet. They are independent of replication. -/
def Admissible : (n : ℕ) → (K → Alphabet n → ℚ) → Prop
  | 0, _ => True
  | n + 1, D =>
     (∀ T : Finset (Alphabet n), T.Nonempty → T.card ≤ Fintype.card K →
       CoMoMIndexAdapter.LocalMinors (inactiveD D) T) ∧
       Admissible n (inactiveD D)

/-- Explicit recursion on alphabet size. At positive size the old array
comes from recursive calls at the new offset populations on the smaller
alphabet. A negative active coordinate exits immediately with zero. -/
noncomputable def evaluate : (n : ℕ) → (K → Alphabet n → ℚ) →
    (K → ℕ) → (Alphabet n →₀ ℤ) → ℚ
  | 0, _, _, _ => 1
  | n + 1, D, m, p =>
    if 0 ≤ p (active (Alphabet n)) then
      activeValueWith D m (fun i => p (Sum.inl i))
        (evaluate n (inactiveD D)) (p (active (Alphabet n))).toNat
        ⟨0, by simp [CoMoMContraction.deg]⟩
    else 0

theorem empty_moments (D : K → Alphabet 0 → ℚ) (m : K → ℕ) :
    moments D m = 1 := by
  unfold moments
  apply Finset.prod_eq_one
  intro k _
  have h : linear D k = 0 := by
    unfold linear
    let _ : IsEmpty (Alphabet 0) := inferInstanceAs (IsEmpty Empty)
    exact Finset.sum_eq_zero (fun j _ => isEmptyElim j)
  simp [factor, h]

/-- The recursively smaller evaluator is the actual signed coefficient
of the reciprocal product at every requested population. -/
theorem evaluate_exact (n : ℕ) (D : K → Alphabet n → ℚ)
    (hD : Admissible n D) (m : K → ℕ) (hm : ∀ k, m k ≠ 0) (p : Alphabet n →₀ ℤ) :
    evaluate n D m p = signedG D m p := by
  induction n generalizing m with
  | zero =>
    have hp : p = 0 := by
      ext r
      exact Empty.elim r
    subst p
    rw [evaluate, signedG_at_nonneg _ _ _ (by simp)]
    change (1 : ℚ) = coeff 0 (moments D m)
    rw [empty_moments]
    simp
  | succ n ih =>
    obtain ⟨minor, tail⟩ := (show _ ∧ _ from hD)
    rw [evaluate]
    by_cases hp : 0 ≤ p (active (Alphabet n))
    · rw [ite_eq_left hp]
      have horacle : ∀ m', (∀ k, m' k ≠ 0) → ∀ q,
          evaluate n (inactiveD D) m' q = signedG (inactiveD D) m' q := by
        intro m' hm' q
        exact ih (inactiveD D) tail m' hm' q
      rw [activeValueWith_exact D m _ _ horacle hm minor]
      exact congrArg (signedG D m) (target_of_nonnegative_active p hp)
    · rw [ite_eq_right hp]
      exact (signedG_negative D m p (lt_of_not_ge hp)).symm

#print axioms activeValueWith_exact
#print axioms empty_moments
#print axioms evaluate_exact
end CoMoMRecursiveEvaluator
