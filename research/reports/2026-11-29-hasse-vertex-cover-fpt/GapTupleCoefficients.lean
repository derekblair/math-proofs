import GapWordCoefficients
import Mathlib

namespace GapTupleCoefficients
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option warn.classDefReducibility false

open scoped BigOperators
open Finsupp MvPowerSeries

variable {T K : Type*} [DecidableEq T] [Fintype T]

abbrev Pop (T : Type*) := T →₀ ℕ

universe u

/-- An actual ordered tuple with one list of labels per gap. -/
def Raw (T : Type u) {K : Type*} : List K → Type u
  | [] => PUnit
  | _ :: gs => List T × Raw T gs

def permitted (allow : K → T → Bool) :
    (gs : List K) → Raw T gs → Prop
  | [], _ => True
  | k :: gs, x => (∀ t ∈ x.1, allow k t = true) ∧ permitted allow gs x.2

noncomputable def population : (gs : List K) → Raw T gs → Pop T
  | [], _ => 0
  | _ :: gs, x => equivFunOnFinite.symm (fun t => x.1.count t) + population gs x.2

def Tuples (allow : K → T → Bool) (gs : List K) (N : Pop T) :=
  {x : Raw T gs // permitted allow gs x ∧ population gs x = N}

abbrev Split (N : Pop T) := ↥(Finset.HasAntidiagonal.antidiagonal N)

theorem split_mem {N : Pop T} {p : Pop T × Pop T} :
    p ∈ Finset.HasAntidiagonal.antidiagonal N ↔ p.1 + p.2 = N := by simp

/-- Separate the first ordered word from the remaining gap tuple, with
their actual populations supplying the antidiagonal index. -/
noncomputable def splitEquiv (allow : K → T → Bool) (k : K) (gs : List K)
    (N : Pop T) :
    Tuples allow (k :: gs) N ≃
      ((p : Split N) ×
        (GapWords.Words (fun t => allow k t = true) p.val.1 × Tuples allow gs p.val.2)) where
  toFun x := by
    let i : Pop T := equivFunOnFinite.symm (fun t => x.val.1.count t)
    let j : Pop T := population gs x.val.2
    exact ⟨⟨(i,j), split_mem.mpr x.property.2⟩,
      ⟨⟨x.val.1, fun t => by simp [i], x.property.1.1⟩, ⟨x.val.2, x.property.1.2, rfl⟩⟩⟩
  invFun x := by
    obtain ⟨p, w, ws⟩ := x
    refine ⟨(w.val, ws.val), ⟨w.property.2, ws.property.1⟩, ?_⟩
    have hw : equivFunOnFinite.symm (fun t => w.val.count t) = p.val.1 := by
      ext t
      simpa using w.property.1 t
    change equivFunOnFinite.symm (fun t => w.val.count t) + population gs ws.val = N
    rw [hw, ws.property.2]
    exact split_mem.mp p.property
  left_inv x := by cases x; rfl
  right_inv x := by
    obtain ⟨p, w, ws⟩ := x
    have hw : equivFunOnFinite.symm (fun t => w.val.count t) = p.val.1 := by
      ext t
      simpa using w.property.1 t
    have hp : (⟨(equivFunOnFinite.symm (fun t => w.val.count t), population gs ws.val),
        split_mem.mpr (by rw [hw, ws.property.2]; exact split_mem.mp p.property)⟩ : Split N) = p :=
      Subtype.ext (Prod.ext hw ws.property.2)
    apply Sigma.ext hp
    -- Casting the multiplicity bounds does not change the raw payload.
    rcases p with ⟨⟨i,j⟩, hpij⟩
    rcases w with ⟨w, hwprop⟩
    rcases ws with ⟨ws, hwsp⟩
    change equivFunOnFinite.symm (fun t => w.count t) = i at hw
    have hws : population gs ws = j := hwsp.2
    subst i
    subst j
    rfl


/-- The zero-gap tuple is unique at zero population and inexistent otherwise. -/
def nilEquiv (allow : K → T → Bool) (N : Pop T) :
    Tuples allow [] N ≃ {_u : Unit // N = 0} where
  toFun x := ⟨(), x.property.2.symm⟩
  invFun x := ⟨PUnit.unit, trivial, x.property.symm⟩
  left_inv x := by
    apply Subtype.ext
    change PUnit.unit = x.val
    cases x.val
    rfl
  right_inv x := by
    apply Subtype.ext
    exact Subsingleton.elim _ _

/-- Finiteness follows recursively by splitting actual tuples at the first gap. -/
noncomputable def finiteTuples (allow : K → T → Bool) :
    (gs : List K) → (N : Pop T) → Fintype (Tuples allow gs N)
  | [], N => Fintype.ofEquiv _ (nilEquiv allow N).symm
  | k :: gs, N => by
    letI : ∀ M : Pop T, Fintype (Tuples allow gs M) := finiteTuples allow gs
    exact Fintype.ofEquiv _ (splitEquiv allow k gs N).symm

/-- Count actual ordered tuples with the given total population. -/
noncomputable def tupleCount (allow : K → T → Bool) (gs : List K) (N : Pop T) : ℕ :=
  @Fintype.card _ (finiteTuples allow gs N)

theorem tupleCount_nil (allow : K → T → Bool) (N : Pop T) :
    tupleCount allow [] N = if N = 0 then 1 else 0 := by
  unfold tupleCount
  letI := finiteTuples allow [] N
  rw [Fintype.card_congr (nilEquiv allow N)]
  by_cases h : N = 0
  · rw [ite_eq_left h]
    letI : Unique {_u : Unit // N = 0} :=
      ⟨⟨⟨(), h⟩⟩, fun _ => Subtype.ext (Subsingleton.elim _ _)⟩
    exact Fintype.card_unique
  · rw [ite_eq_right h]
    letI : IsEmpty {_u : Unit // N = 0} := ⟨fun x => h x.property⟩
    exact Fintype.card_of_isEmpty

theorem tupleCount_cons (allow : K → T → Bool) (k : K) (gs : List K) (N : Pop T) :
    tupleCount allow (k::gs) N =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N,
        GapWords.W (fun t => allow k t = true) p.1 * tupleCount allow gs p.2 := by
  letI : ∀ M : Pop T, Fintype (Tuples allow gs M) := finiteTuples allow gs
  letI := finiteTuples allow (k::gs) N
  unfold tupleCount
  rw [Fintype.card_congr (splitEquiv allow k gs N), Fintype.card_sigma]
  simp only [Fintype.card_prod, GapWords.W]
  symm
  exact Finset.sum_subtype _ (fun _ => Iff.rfl) _


/-- Product of the individual reciprocal linear forms, in gap order. -/
noncomputable def gapSeries (allow : K → T → Bool) (k : K) : MvPowerSeries T ℚ :=
  VertexCoverMoments.moments (GapWordCoefficients.row (fun t => allow k t = true))
    (VertexCoverMoments.bump GapWordCoefficients.z ())

noncomputable def tupleSeries (allow : K → T → Bool) (gs : List K) : MvPowerSeries T ℚ :=
  (gs.map (gapSeries allow)).prod

/-- An exact coefficient counts the actual ordered tuple, with no ordering or
multinomial factor between gaps. All interleaving is internal to each word. -/
theorem coeff_countsTuples (allow : K → T → Bool) (gs : List K) (N : Pop T) :
    MvPowerSeries.coeff N (tupleSeries allow gs) = (tupleCount allow gs N : ℚ) := by
  induction gs generalizing N with
  | nil =>
    rw [tupleCount_nil]
    simp [tupleSeries, MvPowerSeries.coeff_one, Nat.cast_ite]
  | cons k gs ih =>
    rw [tupleCount_cons, Nat.cast_sum]
    simp only [tupleSeries, List.map_cons, List.prod_cons, MvPowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    intro p _
    rw [Nat.cast_mul]
    have hg : MvPowerSeries.coeff p.1 (gapSeries allow k) =
        (GapWords.W (fun t => allow k t = true) p.1 : ℚ) :=
      GapWordCoefficients.gapCoeff_countsWords (fun t => allow k t = true) p.1
    rw [hg]
    exact congrArg (fun a : ℚ => (GapWords.W (fun t => allow k t = true) p.1 : ℚ) * a)
      (ih p.2)

#print axioms coeff_countsTuples
#print axioms tupleCount_cons
#print axioms splitEquiv
end GapTupleCoefficients
