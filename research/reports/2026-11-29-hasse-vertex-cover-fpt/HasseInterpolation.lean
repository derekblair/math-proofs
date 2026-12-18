import HasseLabelCount
import CoMoMRecursiveGeneric

/-! Evaluate the word count on the actual zero-one matrix by
integer perturbation and exact rational interpolation. -/
namespace HasseCounting
open CoMoMRecursiveEvaluator CoMoMRecursiveGeneric CoMoMGenericMinors
open CoMoMActualStep CoMoMCoefficientGrowth GapTupleCoefficients VertexCoverMoments

variable {K T : Type} [Fintype T]

def matrix (a : K → T → Bool) (i : K) := GapWordCoefficients.row (fun t => a i t = true) ()

theorem one_row (a : K → T → Bool) (i : K) : gapSeries a i = factor (matrix a) i := by
  simp [gapSeries, moments, bump, GapWordCoefficients.z, factor, linear, matrix]

variable [Fintype K] [DecidableEq K]

theorem rows_product (a : K → T → Bool) (l : List K)
    (nd : l.Nodup) (all : ∀ i, i ∈ l) :
    moments (matrix a) (fun _ => 1) = tupleSeries a l := by
  have e : l.toFinset = Finset.univ := by ext; simp [all]
  simp only [moments,pow_one,tupleSeries,funext (one_row a)]
  rw [← e,List.prod_toFinset _ nd]

noncomputable def signed (N : Pop T) : T →₀ ℤ := N.mapRange (fun n : ℕ => (n : ℤ)) rfl

omit [Fintype T] in
theorem signed_nat (N : Pop T) : natPop (signed N) = N := by
  ext
  simp [natPop,signed]

noncomputable def serial (T : Type) [Fintype T] (t : T) : ℕ := (Fintype.equivFin T t).val

theorem serial_injective (T : Type) [Fintype T] : Function.Injective (serial T) :=
  fun _ _ h => (Fintype.equivFin T).injective (Fin.ext h)

variable {r : ℕ}

noncomputable def solve (a : K → Alphabet r → Bool) (N : Pop (Alphabet r)) : ℚ :=
  let D := matrix a
  let B := integerMatrix (serial K) (serial (Alphabet r))
  (Lagrange.interpolate (recursiveGoodSamples r D B (populationDegree N)) id
    (fun t => evaluate r (perturb D B t) (fun _ => 1) (signed N))).eval 0

theorem solve_exact (a : K → Alphabet r → Bool) (N : Pop (Alphabet r))
    (l : List K) (nd : l.Nodup) (all : ∀ i, i ∈ l) :
    solve a N = (tupleCount a l N : ℚ) := by
  have h := interpolateIntegerPerturbedEvaluator r (matrix a) _ _ (serial_injective K)
    (serial_injective (Alphabet r)) (fun _ => 1) (by simp) (signed N)
  rw [signed_nat,signedG_at_nonneg _ _ _ (by simp [signed]),signed_nat,G,
    rows_product a l nd all,coeff_countsTuples] at h
  exact h

noncomputable def labeledSolve {V : Type} [Fintype V] (kind : V → Alphabet r)
    (a : K → Alphabet r → Bool) : ℚ :=
  solve a (census kind) * ∏ t, ((census kind t).factorial : ℚ)

theorem labeled_solve {V : Type} [Fintype V] [DecidableEq V] (kind : V → Alphabet r)
    (a : K → Alphabet r → Bool) :
    labeledSolve kind a = Nat.card (Board (fun i x => a i (kind x) = true)) := by
  let l := (Finset.univ : Finset K).toList
  have nd : l.Nodup := Finset.nodup_toList _
  have all : ∀ i, i ∈ l := by simp [l]
  rw [labeledSolve,solve_exact a _ l nd all,board_count kind a l nd all,
    Nat.cast_mul,Nat.cast_prod]

end HasseCounting
