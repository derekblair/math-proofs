import HasseExecutableGrid
import HasseNumbering

/-! Complete executable rational evaluation on a strict relation.
The proof counts the same labeled slot fillings as the specification,
so neither type numbering nor row ordering affects the answer. -/
namespace HasseCounting.Exec
open CoMoMRecursiveEvaluator CoMoMGenericMinors CoMoMCoefficientGrowth
open HasseVertexCoverFPT TypeWordLabeling HasseFixedCoreCount

variable {V : Type} [Fintype V] [DecidableEq V] [PartialOrder V] [DecidableLT V]

def tally (c : List V) (t : Alphabet (types c.length)) : ℕ :=
  Fintype.card (Fiber (kind c) t)

def exponent (r : ℕ) (i : Alphabet r) := (number r i).val

def fixed (c : List V) : ℚ :=
  let N := tally c
  let B := integerMatrix (fun i : Slot c => i.val) (exponent (types c.length))
  recover (matrix (accept c)) B (Fintype.card V) (fun t => N t) *
    ∏ t, ((N t).factorial : ℚ)

theorem fixed_eq (c : List V) : fixed c = fixedSolve c := by
  let N := census (kind c)
  let l := (Finset.univ : Finset (Slot c)).toList
  have nd : l.Nodup := Finset.nodup_toList _
  have all : ∀ i, i ∈ l := by simp [l]
  have tall : tally c = ⇑N := funext fun t => (census_apply _ _).symm
  have ex : Function.Injective (exponent (types c.length)) :=
    fun _ _ h => (number _).injective (Fin.ext h)
  have p : (fun t => (N t : ℤ)) = ⇑(signed N) := by
    funext t
    simp [signed]
  have z : (fun i x => allows c i (typeOf c x) = true) = fits c := by
    funext i x
    simp [allows,typeOf,accepts_iff]
  have v : fixed c = labeledSolve (kind c) (accept c) := by
    unfold fixed labeledSolve
    dsimp only
    rw [tall,← census_mass (kind c),p,
      recover_exact _ N _ _ (fun _ _ h => Fin.ext h) ex l nd all,solve_exact _ _ l nd all]
  rw [v,labeled_solve,accepts_kind,fixedSolve,labeled_solve,z]

def total (I : Input) : ℚ := ∑ c ∈ candidates I, fixed c

theorem total_eq (I : Input) : total I = (count I : ℚ) := by
  rw [← answer_exact,total,candidates_eq,answer,orderedSolve]
  simp only [fixed_eq,Finset.sum_coe_sort]

def output (I : Input) : List Bool := encodeCount (total I).num.toNat

theorem output_eq (I : Input) : output I = encodeCount (count I) := by
  simp [output,total_eq]

end HasseCounting.Exec
