import HasseExecutableRows

/-! A single active-coordinate traversal. Both the current array
and the right side of each solve are materialized before reuse. -/
namespace HasseCounting.Exec
open CoMoMActualStep CoMoMActualLoop CoMoMSquareSystem CoMoMIndexAdapter
open VertexCoverMoments CoMoMRecursiveEvaluator

variable {J K : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

def base (D : K → Coord J → ℚ) (m : K → ℕ) (s : ℕ)
    (old : Unknown J K → ℚ) (a : OffsetLE J (Fintype.card K)) : ℚ :=
  (∑ k, ((m k : ℚ) * D k (active J)) * old (k,a)) / ((s : ℚ)+1)

def rhs (D : K → Coord J → ℚ) (m : K → ℕ) (N : J → ℤ)
    (s : ℕ) (old : Unknown J K → ℚ) : Row J K → ℚ
  | .inl (k,a) =>
      base D m s old (liftBelow a) + D k (active J) * old (k,liftBelow a)
  | .inr (r,a) =>
      base D m s old (liftBelow a) * ((N r - (a.val r : ℤ) : ℤ) : ℚ)

omit [DecidableEq K] in
theorem rhs_eq (D : K → Coord J → ℚ) (m : K → ℕ) (N : J → ℤ)
    (s : ℕ) (old : Unknown J K → ℚ) :
    rhs D m N s old = activeRhs D m N s old := by
  funext i
  rcases i with ⟨k,a⟩|⟨r,a⟩ <;> rfl

def initial (m : K → ℕ) (N : J → ℤ) (child : (K → ℕ) → (J → ℤ) → ℚ)
    (u : Unknown J K) : ℚ := child (bump m u.1) (fun i => N i - u.2.val i)

def advance (D : K → Coord J → ℚ) (m : K → ℕ) (N : J → ℤ)
    (s : ℕ) (old : Table (Unknown J K)) : Table (Unknown J K) :=
  letI := offsetEnum J (Fintype.card K)
  letI := belowEnum J (Fintype.card K)
  let b := freeze (rhs D m N s (read old))
  freeze (stepSolve (inactiveD D) (fun k => (m k : ℚ)) (read b))

def run (D : K → Coord J → ℚ) (m : K → ℕ) (N : J → ℤ)
    (child : (K → ℕ) → (J → ℤ) → ℚ) : ℕ → Table (Unknown J K)
  | 0 =>
    letI := offsetEnum J (Fintype.card K)
    freeze (initial m N child)
  | s+1 => advance D m N s (run D m N child s)

theorem run_card (D : K → Coord J → ℚ) (m : K → ℕ) (N : J → ℤ)
    (child : (K → ℕ) → (J → ℤ) → ℚ) (s : ℕ) :
    (run D m N child s).card =
      Fintype.card K * (Fintype.card J + Fintype.card K).choose (Fintype.card K) := by
  have e : offsetEnum J (Fintype.card K) = offsetLEFintype (Fintype.card K) :=
    Subsingleton.elim _ _
  cases s <;> simp only [run,advance,freeze_card,Unknown,Fintype.card_prod] <;>
    rw [e,offsetLE_card]

theorem run_eq (D : K → Coord J → ℚ) (m : K → ℕ) (N : J → ℤ)
    (child : (K → ℕ) → (J → ℤ) → ℚ) (oracle : (K → ℕ) → (J →₀ ℤ) → ℚ)
    (ok : ∀ b, (∀ k, b k ≠ 0) → ∀ p : J →₀ ℤ, child b p = oracle b p)
    (hm : ∀ k, m k ≠ 0)
    (minor : ∀ T : Finset J, T.Nonempty → T.card ≤ Fintype.card K →
      LocalMinors (inactiveD D) T) (s : ℕ) :
    read (run D m N child s) = activeRunWith D m N oracle s := by
  induction s with
  | zero =>
    simp only [run,read_freeze,activeRunWith]
    funext u
    have g : ∀ k, bump m u.1 k ≠ 0 := by
      intro k
      by_cases h : k = u.1
      · subst k; simp [bump]
      · simpa [bump,h] using hm k
    have t := ok _ g (inactiveTarget N u.2.val)
    rw [show ⇑(inactiveTarget N u.2.val) = (fun i => N i - u.2.val i) by funext; simp] at t
    exact t
  | succ s ih =>
    simp only [run,advance,read_freeze,ih,rhs_eq,activeRunWith]
    exact stepSolve_eq _ _ _ (fun k => by exact_mod_cast hm k) minor

end HasseCounting.Exec
