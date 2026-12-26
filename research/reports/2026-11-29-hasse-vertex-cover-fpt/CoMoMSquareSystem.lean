import CoMoMIndexAdapter

namespace CoMoMSquareSystem
open CoMoMContraction CoMoMSectorIndices CoMoMIndexAdapter
open scoped BigOperators
set_option linter.unusedSectionVars false

abbrev OffsetLE (ι : Type*) [Fintype ι] [DecidableEq ι] (M : ℕ) :=
  {a : ι → ℕ // deg a ≤ M}

abbrev OffsetBelow (ι : Type*) [Fintype ι] [DecidableEq ι] (M : ℕ) :=
  {a : ι → ℕ // deg a < M}

/-- Reindex a bounded-degree vector by an arbitrary equivalence. -/
noncomputable def offsetReindex {ι τ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype τ] [DecidableEq τ] (e : ι ≃ τ) (M : ℕ) :
    OffsetLE ι M ≃ OffsetLE τ M where
  toFun a := ⟨a.val ∘ e.symm, ((e.symm.sum_comp a.val).trans_le a.prop)⟩
  invFun b := ⟨b.val ∘ e, ((e.sum_comp b.val).trans_le b.prop)⟩
  left_inv a := by ext i; simp
  right_inv b := by ext i; simp

/-- Add a final slack exponent to turn an upper degree bound into equality. -/
noncomputable def slackEquiv (j M : ℕ) :
    OffsetLE (Fin j) M ≃ DegreeIndex (j+1) M :=
  (Equiv.mk
    (fun a : OffsetLE (Fin j) M => (⟨(a.val, M-deg a.val), by
      have h := a.prop
      change deg a.val + (M-deg a.val) = M
      omega⟩ : {bq : (Fin j → ℕ) × ℕ // (∑ i, bq.1 i)+bq.2=M}))
    (fun bq => ⟨bq.val.1, by
      have h := bq.prop
      change deg bq.val.1+bq.val.2=M at h
      omega⟩)
    (fun a => rfl)
    (fun bq => by
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · have h := bq.prop
        change deg bq.val.1+bq.val.2=M at h
        change M-deg bq.val.1=bq.val.2
        omega)).trans (splitExponent j M).symm

noncomputable def offsetSlack {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ℕ) :
    OffsetLE ι M ≃ DegreeIndex (Fintype.card ι+1) M :=
  (offsetReindex (Fintype.equivFin ι) M).trans (slackEquiv (Fintype.card ι) M)

noncomputable instance offsetLEFintype {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ℕ) :
    Fintype (OffsetLE ι M) := Fintype.ofEquiv _ (offsetSlack M).symm

/-- Strictly-below-(M+1) offsets are precisely degree-at-most-M offsets. -/
def offsetBelowSucc {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ℕ) :
    OffsetBelow ι (M+1) ≃ OffsetLE ι M :=
  Equiv.subtypeEquivRight (fun _ => Nat.lt_succ_iff)

instance offsetBelowZeroEmpty {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsEmpty (OffsetBelow ι 0) := ⟨fun a => (Nat.not_lt_zero _ a.prop)⟩

noncomputable instance offsetBelowFintype {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ℕ) :
    Fintype (OffsetBelow ι M) := by
  cases M with
  | zero => exact Fintype.ofIsEmpty
  | succ n => exact Fintype.ofEquiv _ (offsetBelowSucc n).symm

theorem offsetLE_card (ι : Type*) [Fintype ι] [DecidableEq ι] (M : ℕ) :
    Fintype.card (OffsetLE ι M) = (Fintype.card ι+M).choose M := by
  rw [Fintype.card_congr (offsetSlack (ι := ι) M), degreeIndex_card]
  have h : Fintype.card ι+1+M-1=Fintype.card ι+M := by omega
  rw [h]

theorem offsetBelow_succ_card (ι : Type*) [Fintype ι] [DecidableEq ι] (M : ℕ) :
    Fintype.card (OffsetBelow ι (M+1)) = (Fintype.card ι+M).choose M := by
  rw [Fintype.card_congr (offsetBelowSucc (ι := ι) M), offsetLE_card]

/-- The rows of the truncated coefficient operator are tagged by the two
actual equation kinds, not arbitrarily padded to make a square. -/
abbrev Unknown (ι κ : Type*) [Fintype ι] [DecidableEq ι] [Fintype κ] :=
  κ × OffsetLE ι (Fintype.card κ)
abbrev Row (ι κ : Type*) [Fintype ι] [DecidableEq ι] [Fintype κ] :=
  (κ × OffsetBelow ι (Fintype.card κ)) ⊕ (ι × OffsetBelow ι (Fintype.card κ))

/-- The exact inactive-offset count makes the full CE/PC operator square. -/
theorem squareIndex_card (ι κ : Type*) [Fintype ι] [DecidableEq ι] [Fintype κ] :
    Fintype.card (Unknown ι κ) = Fintype.card (Row ι κ) := by
  simp only [Unknown, Row, Fintype.card_prod, Fintype.card_sum, offsetLE_card]
  cases hM : Fintype.card κ with
  | zero => simp
  | succ n =>
    rw [offsetBelow_succ_card, ← Nat.add_mul, Nat.add_comm (n+1) (Fintype.card ι)]
    simpa only [← Nat.add_assoc, mul_comm] using
      (Nat.add_one_mul_choose_eq (Fintype.card ι+n) n).symm

noncomputable def squareIndexEquiv (ι κ : Type*) [Fintype ι] [DecidableEq ι] [Fintype κ] :
    Unknown ι κ ≃ Row ι κ :=
  Fintype.equivOfCardEq (squareIndex_card ι κ)

section System
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- A lower offset itself and its one-coordinate successors are truncated
unknown indices. -/
def liftBelow {M : ℕ} (a : OffsetBelow ι M) : OffsetLE ι M :=
  ⟨a.val, a.prop.le⟩

def liftStep {M : ℕ} (a : OffsetBelow ι M) (r : ι) : OffsetLE ι M :=
  ⟨a.val + e r, by rw [deg_add, deg_unit]; exact a.prop⟩

noncomputable def ceWeight (D : κ → ι → ℚ)
    (u : κ × OffsetBelow ι (Fintype.card κ)) : (Unknown ι κ → ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.proj (u.1,liftBelow u.2) -
    ∑ r, D u.1 r • LinearMap.proj (u.1,liftStep u.2 r)

noncomputable def pcWeight (D : κ → ι → ℚ) (m : κ → ℚ)
    (u : ι × OffsetBelow ι (Fintype.card κ)) : (Unknown ι κ → ℚ) →ₗ[ℚ] ℚ :=
  ∑ k, (m k * D k u.1) • LinearMap.proj (k,liftStep u.2 u.1)

/-- Actual linear operator on the truncated unknown array. This is the
normalization with CE rows `f(k,a)-∑D f(k,a+e)`. -/
noncomputable def systemOp (D : κ → ι → ℚ) (m : κ → ℚ) :
    (Unknown ι κ → ℚ) →ₗ[ℚ] (Row ι κ → ℚ) :=
  LinearMap.pi (Sum.elim (ceWeight D) (pcWeight D m))

@[simp] theorem systemOp_ce (D : κ → ι → ℚ) (m : κ → ℚ) (u : Unknown ι κ → ℚ)
    (k : κ) (a : OffsetBelow ι (Fintype.card κ)) :
    systemOp D m u (Sum.inl (k,a)) =
      u (k,liftBelow a) - ∑ r, D k r * u (k,liftStep a r) := by
  simp [systemOp, ceWeight, LinearMap.sum_apply]

@[simp] theorem systemOp_pc (D : κ → ι → ℚ) (m : κ → ℚ) (u : Unknown ι κ → ℚ)
    (r : ι) (a : OffsetBelow ι (Fintype.card κ)) :
    systemOp D m u (Sum.inr (r,a)) = ∑ k, m k * D k r * u (k,liftStep a r) := by
  simp [systemOp, pcWeight, LinearMap.sum_apply]

/-- Zero-extension is harmless because CE and PC refer only to coefficients
within the chosen truncation. -/
noncomputable def extendUnknown (u : Unknown ι κ → ℚ) (k : κ) (a : ι → ℕ) : ℚ :=
  if h : deg a ≤ Fintype.card κ then u (k,⟨a,h⟩) else 0

@[simp] theorem extendUnknown_of_le (u : Unknown ι κ → ℚ) (k : κ) (a : ι → ℕ)
    (h : deg a ≤ Fintype.card κ) : extendUnknown u k a = u (k,⟨a,h⟩) := by
  simp [extendUnknown,h]

/-- The verified homogeneous CE/PC kernel theorem applies to the kernel
of this concrete coefficient operator. -/
theorem systemOp_kernel_zero [DecidableEq κ]
    (D : κ → ι → ℚ) (m : κ → ℚ) (hm : ∀ k, m k ≠ 0)
    (hminor : ∀ T : Finset ι, T.Nonempty → T.card ≤ Fintype.card κ → LocalMinors D T)
    (u : Unknown ι κ → ℚ) (hu : systemOp D m u = 0) : u = 0 := by
  have hce (k : κ) (a : ι → ℕ) (h : deg a < Fintype.card κ) :
      extendUnknown u k a = ∑ r, D k r * extendUnknown u k (a+e r) := by
    have q := congrFun hu (Sum.inl (k,⟨a,h⟩))
    rw [systemOp_ce] at q
    have hh (r : ι) : extendUnknown u k (a+e r) = u (k,liftStep ⟨a,h⟩ r) :=
      extendUnknown_of_le u k _ (liftStep ⟨a,h⟩ r).prop
    rw [extendUnknown_of_le u k a h.le]
    simp only [hh]
    exact sub_eq_zero.mp q
  have hpc (a : ι → ℕ) (r : ι) (h : deg a < Fintype.card κ) :
      (∑ k, m k * D k r * extendUnknown u k (a+e r)) = 0 := by
    have q := congrFun hu (Sum.inr (r,⟨a,h⟩))
    rw [systemOp_pc] at q
    have hh (k : κ) : extendUnknown u k (a+e r) = u (k,liftStep ⟨a,h⟩ r) :=
      extendUnknown_of_le u k _ (liftStep ⟨a,h⟩ r).prop
    simp only [hh]
    exact q
  have hz := globalKernel_zero D m (extendUnknown u) hm hminor hce hpc
  funext x
  exact (extendUnknown_of_le u x.1 x.2.val x.2.prop).symm.trans
    (hz x.1 x.2.val x.2.prop)

theorem systemOp_bijective [DecidableEq κ]
    (D : κ → ι → ℚ) (m : κ → ℚ) (hm : ∀ k, m k ≠ 0)
    (hminor : ∀ T : Finset ι, T.Nonempty → T.card ≤ Fintype.card κ → LocalMinors D T) :
    Function.Bijective (systemOp D m) := by
  have hinj : Function.Injective (systemOp D m) := by
    intro u v huv
    apply sub_eq_zero.mp
    apply systemOp_kernel_zero D m hm hminor
    rw [map_sub, huv, sub_self]
  have hdim : Module.finrank ℚ (Unknown ι κ → ℚ) =
      Module.finrank ℚ (Row ι κ → ℚ) := by
    simpa only [Module.finrank_fintype_fun_eq_card] using squareIndex_card ι κ
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

/-- Each inhomogeneous right-hand side has exactly one array solution. -/
theorem uniqueRhs_solution [DecidableEq κ]
    (D : κ → ι → ℚ) (m : κ → ℚ) (hm : ∀ k, m k ≠ 0)
    (hminor : ∀ T : Finset ι, T.Nonempty → T.card ≤ Fintype.card κ → LocalMinors D T)
    (rhs : Row ι κ → ℚ) :
    ∃! u : Unknown ι κ → ℚ, systemOp D m u = rhs := by
  obtain ⟨hi,hs⟩ := systemOp_bijective D m hm hminor
  obtain ⟨u,hu⟩ := hs rhs
  exact ⟨u,hu,fun v hv => hi (hv.trans hu.symm)⟩

/-- The coefficient matrix in the canonical indicator bases. -/
noncomputable def systemMatrix (D : κ → ι → ℚ) (m : κ → ℚ) :
    Matrix (Row ι κ) (Unknown ι κ) ℚ := by
  classical
  exact LinearMap.toMatrix' (systemOp D m)

theorem systemMatrix_mulVec (D : κ → ι → ℚ) (m : κ → ℚ) (u : Unknown ι κ → ℚ) :
    (systemMatrix D m).mulVec u = systemOp D m u := by
  classical
  exact LinearMap.toMatrix'_mulVec (systemOp D m) u

/-- Reindex only the rows, leaving the unknown coordinates untouched. -/
noncomputable def squareSystemMatrix (D : κ → ι → ℚ) (m : κ → ℚ) :
    Matrix (Unknown ι κ) (Unknown ι κ) ℚ :=
  fun r c => systemMatrix D m (squareIndexEquiv ι κ r) c

theorem squareSystemMatrix_mulVec (D : κ → ι → ℚ) (m : κ → ℚ)
    (u : Unknown ι κ → ℚ) (r : Unknown ι κ) :
    (squareSystemMatrix D m).mulVec u r =
      systemOp D m u (squareIndexEquiv ι κ r) := by
  exact congrFun (systemMatrix_mulVec D m u) (squareIndexEquiv ι κ r)

theorem squareSystemMatrix_det_ne_zero [DecidableEq κ]
    (D : κ → ι → ℚ) (m : κ → ℚ) (hm : ∀ k, m k ≠ 0)
    (hminor : ∀ T : Finset ι, T.Nonempty → T.card ≤ Fintype.card κ → LocalMinors D T) :
    (squareSystemMatrix D m).det ≠ 0 := by
  have hi : Function.Injective (squareSystemMatrix D m).mulVec := by
    intro u v h
    apply (systemOp_bijective D m hm hminor).1
    funext row
    obtain ⟨r,rfl⟩ := (squareIndexEquiv ι κ).surjective row
    simpa only [squareSystemMatrix_mulVec] using congrFun h r
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_injective_iff_isUnit.mp hi))

/-- One exact choice of solution, via the rational matrix inverse, with a
separate proof that it satisfies the original two row types. -/
noncomputable def exactArraySolve [DecidableEq κ]
    (D : κ → ι → ℚ) (m : κ → ℚ) (rhs : Row ι κ → ℚ) : Unknown ι κ → ℚ :=
  (squareSystemMatrix D m)⁻¹ |>.mulVec (rhs ∘ squareIndexEquiv ι κ)

theorem exactArraySolve_correct [DecidableEq κ]
    (D : κ → ι → ℚ) (m : κ → ℚ) (hm : ∀ k, m k ≠ 0)
    (hminor : ∀ T : Finset ι, T.Nonempty → T.card ≤ Fintype.card κ → LocalMinors D T)
    (rhs : Row ι κ → ℚ) : systemOp D m (exactArraySolve D m rhs) = rhs := by
  have hh : (squareSystemMatrix D m).mulVec (exactArraySolve D m rhs) =
      rhs ∘ squareIndexEquiv ι κ := by
    rw [exactArraySolve, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
        (squareSystemMatrix_det_ne_zero D m hm hminor)), Matrix.one_mulVec]
  funext row
  obtain ⟨r,rfl⟩ := (squareIndexEquiv ι κ).surjective row
  simpa only [squareSystemMatrix_mulVec, Function.comp_apply] using congrFun hh r

end System

#print axioms offsetSlack
#print axioms offsetLE_card
#print axioms offsetBelow_succ_card
#print axioms squareIndex_card
#print axioms systemOp_ce
#print axioms systemOp_pc
#print axioms systemOp_kernel_zero
#print axioms systemOp_bijective
#print axioms uniqueRhs_solution
#print axioms systemMatrix_mulVec
#print axioms squareSystemMatrix_det_ne_zero
#print axioms exactArraySolve_correct
end CoMoMSquareSystem
