import HasseSystemSize

/-! Implement a successor cell by a quotient of two determinants
of the actual recurrence. Its right side uses the previous array.
Both determinants have bounded fraction representations before
division and the quotient is the next normalized integer. -/
namespace HasseCounting
open CoMoMRecursiveEvaluator CoMoMActualStep CoMoMActualLoop CoMoMSquareSystem
open CoMoMRecursiveGeneric VertexCoverMoments

def cellFactor (R M : ℕ) := bitFactor R M + entryFactor R M + (M+R)
def cellBudget (R M n : ℕ) := cellFactor R M * (n+1)^2

theorem cell_parts (R M n : ℕ) :
    bitBudget R M n ≤ cellBudget R M n ∧ entrySize R M n ≤ cellBudget R M n ∧
    M+R ≤ cellBudget R M n := by
  have e : entrySize R M n ≤ entryFactor R M*(n+1) := by
    unfold entrySize entryFactor
    rw [Nat.add_mul,Nat.one_mul]
    refine Nat.add_le_add (by omega) ?_
    rw [Nat.mul_right_comm (gridFactor R M)]
    exact Nat.mul_le_mul_right _ (grid_bound le_rfl le_rfl _)
  have f := e.trans (Nat.mul_le_mul_left _ (show n+1 ≤ (n+1)^2 by
    rw [sq]
    exact Nat.le_mul_of_pos_right _ (by omega)))
  have g : M+R ≤ (M+R)*(n+1)^2 := Nat.le_mul_of_pos_right _ (by positivity)
  have b := bit_budget R M n
  unfold cellBudget cellFactor
  rw [Nat.add_mul,Nat.add_mul]
  omega

def solveBudget (R M n : ℕ) :=
  detBudget (width R M) (rowBudget (R+M) (cellBudget R M n))

variable {K : Type} [Fintype K] [DecidableEq K] {R M n r : ℕ}
    {D : K → Alphabet (r+1) → ℚ} {m : K → ℕ} {p : Alphabet (r+1) →₀ ℤ}

noncomputable def cells (D : K → Alphabet (r+1) → ℚ) (m : K → ℕ)
    (p : Alphabet (r+1) →₀ ℤ) : ℕ → Unknown (Alphabet r) K → ℚ :=
  let N := fun i : Alphabet r => p (Sum.inl i)
  update (J := Alphabet r) D m N (fun j => (batch r (inactiveD D) (bump m j.1)
    (inactiveTarget N j.2.val)).value)

theorem Ready.cramer (h : Ready R M n (r+1) D m p) (hk : Fintype.card K ≤ M)
    (s : ℕ) (hs : s+1 ≤ n) (i : Unknown (Alphabet r) K) :
    let A := squareSystemMatrix (inactiveD D) (fun k => (m k : ℚ))
    let rhs := activeRhs (I := Alphabet r) D m (fun j => p (Sum.inl j)) s (cells D m p s)
    let v := rhs ∘ squareIndexEquiv (Alphabet r) K
    A.det ≠ 0 ∧ Fraction A.det (solveBudget R M n) ∧
    Fraction (A.updateCol i v).det (solveBudget R M n) ∧
    (A.updateCol i v).det / A.det = cells D m p (s+1) i := by
  intro A rhs v
  let d := inactiveD (I := Alphabet r) D
  let a := fun k => (m k : ℚ)
  let x := cells D m p (s+1)
  obtain ⟨bc,be,bm⟩ := cell_parts R M n
  have hu (u) : Fraction (x u) (cellBudget R M n) := by
    obtain ⟨z,hz,eq⟩ := h.stored (s+1) hs u
    change x u = (z : ℚ) at eq
    rw [eq]
    exact (Fraction.nat hz.le).mono bc
  have hd (k j) : Fraction (d k j) (cellBudget R M n) := by
    obtain ⟨z,hz,eq⟩ := h.entries k (Sum.inl j)
    change d k j = (z : ℚ) at eq
    rw [eq]
    exact Fraction.nat ((hz.trans be).trans Nat.lt_two_pow_self.le)
  have hm (k) : Fraction (a k) (cellBudget R M n) := by
    have u := Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    have t : m k ≤ M+R := by have := h.copies; omega
    exact Fraction.nat ((t.trans bm).trans Nat.lt_two_pow_self.le)
  have j : Fintype.card (Alphabet r) ≤ R := (cardAlphabet r).le.trans (Nat.le_of_succ_le h.dim)
  have u : Fintype.card (Unknown (Alphabet r) K) ≤ width R M := by
    rw [Fintype.card_prod,offsetLE_card]
    exact Nat.mul_le_mul hk ((Nat.choose_le_two_pow ..).trans
      (Nat.pow_le_pow_right (by decide) (Nat.add_le_add j hk)))
  have g := h.generic
  rw [Admissible] at g
  have ha (k) : a k ≠ 0 := by
    change (m k : ℚ) ≠ 0
    exact_mod_cast h.positive k
  have nz : A.det ≠ 0 := squareSystemMatrix_det_ne_zero d a ha g.1
  have e : systemOp d a x = rhs := by
    change systemOp d a (exactArraySolve d a rhs) = rhs
    exact exactArraySolve_correct d a ha g.1 rhs
  have q : A.mulVec x = v := by
    funext l
    exact (squareSystemMatrix_mulVec d a x l).trans (congrFun e _)
  have hJ := j.trans (Nat.le_add_right R M)
  have hK := hk.trans (Nat.le_add_left M R)
  refine ⟨nz,cramer_size A v x i u (system_size hJ hK hd hm) ?_ nz q⟩
  intro l
  exact (congrArg (fun y => Fraction y (rowBudget (R+M) (cellBudget R M n)))
    (congrFun e (squareIndexEquiv _ _ l))).mp (row_size hJ hK hd hm x hu _)

end HasseCounting
