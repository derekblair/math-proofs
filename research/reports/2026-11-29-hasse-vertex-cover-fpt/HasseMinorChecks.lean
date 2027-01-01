import HasseMinorOrder

/-! Test the raw and augmented minors on the selected subtypes.
An extra option value represents the extra station or constant
column. Relate this convention to the formal last-coordinate one. -/
namespace HasseCounting.Exec
open CoMoMIndexAdapter CoMoMGenericMinors ConcreteStarForms

variable {J K : Type} [Fintype K] [DecidableEq K] {T : Finset J}
    (I : MinorI K T.card)

theorem sameSize (T : Finset J) (I : MinorI K T.card) :
    Fintype.card ↥I.val = Fintype.card ↥T := by
  rw [Fintype.card_coe,Fintype.card_coe]
  exact (Finset.mem_powersetCard.mp I.property).2

def raw (D : K → J → ℚ) (T : Finset J) (I : MinorI K T.card) :
    Matrix ↥I.val ↥T ℚ := fun i j => D i.val j.val

def aug (D : K → J → ℚ) (T : Finset J) (I : MinorI K T.card) (k : K) :
    Matrix (Option ↥I.val) (Option ↥T) ℚ
  | _, none => 1
  | none, some j => D k j.val
  | some i, some j => D i.val j.val

variable [DecidableEq J]

def checkRaw (D : K → J → ℚ) (T : Finset J) (I : MinorI K T.card) : Bool :=
  decide (absolute (sameSize T I) (raw D T I) ≠ 0)

def checkAug (D : K → J → ℚ) (T : Finset J) (I : MinorI K T.card) (k : K) : Bool :=
  decide (absolute (by rw [Fintype.card_option,Fintype.card_option,sameSize T I])
    (aug D T I k) ≠ 0)

noncomputable def stationOrder (T : Finset J) (I : MinorI K T.card) :
    Fin T.card ≃ ↥I.val :=
  (Finset.equivFinOfCardEq (Finset.mem_powersetCard.mp I.property).2).symm

theorem checkRaw_iff (D : K → J → ℚ) (T : Finset J) (I : MinorI K T.card) :
    checkRaw D T I = true ↔ (starMinor Finset.univ (localCoefficients D T) I).det ≠ 0 := by
  rw [checkRaw,decide_eq_true_eq,absolute_eq _ _ (stationOrder T I) (localOrder T).symm,
    ne_eq,abs_eq_zero]
  rfl

theorem checkAug_iff (D : K → J → ℚ) (T : Finset J) (I : MinorI K T.card) (k : K) :
    checkAug D T I k = true ↔
      (stackedAug (starMinor Finset.univ (localCoefficients D T) I)
        (localCoefficients D T k)).det ≠ 0 := by
  let a := finSuccEquivLast.trans (Equiv.optionCongr (stationOrder T I))
  let b := finSuccEquivLast.trans (Equiv.optionCongr (localOrder T).symm)
  have e : (aug D T I k).submatrix a b =
      stackedAug (starMinor Finset.univ (localCoefficients D T) I)
        (localCoefficients D T k) := by
    ext i j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [Matrix.submatrix_apply,b,Equiv.trans_apply,finSuccEquivLast_last]
      simp [Equiv.optionCongr,aug,stackedAug]
    · refine Fin.lastCases ?_ (fun i => ?_) i <;>
        simp [a,b,Equiv.optionCongr,aug,stackedAug,localCoefficients,starMinor,stationOrder]
  rw [checkAug,decide_eq_true_eq,absolute_eq _ _ a b,ne_eq,abs_eq_zero,e]

variable [Fintype J]

def test (D : K → J → ℚ) : Bool :=
  decide (∀ T : Finset J, (∀ I, checkRaw D T I = true) ∧
    ∀ (I : MinorI K T.card) (k : K), k ∈ Finset.univ \ I.val → checkAug D T I k = true)

theorem test_iff (D : K → J → ℚ) : test D = true ↔ ∀ T, LocalMinors D T := by
  simp only [test,decide_eq_true_eq,LocalMinors,checkRaw_iff,checkAug_iff]

end HasseCounting.Exec
