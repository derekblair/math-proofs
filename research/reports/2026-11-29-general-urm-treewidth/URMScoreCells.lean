import URMRootMass
import URMArithmetic

namespace URMForestLift.Reduction.Summary.Bits.Program
open URMTreewidth Finset URMUnrank
open scoped Classical
noncomputable section

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ}
    {G : SimpleGraph V} {td : NiceTD V} {M : Finset (Sym2 V)}

def candidatesAt (G : SimpleGraph V) (a : Input V) (w : ℤ) :=
  fiber (univ.filter fun M => IsMatching G M ∧ signedWeight a.weight M = w)
    a.required a.allowed

def uniqueAt (G : SimpleGraph V) (a : Input V) (w : ℤ) :=
  (candidatesAt G a w).filter (IsUniquelyRestricted G)

/-- Sum individually signed endpoint orders before cancelling any of them. -/
def polynomialAt (td : NiceTD V) (G : SimpleGraph V) (a : Input V) (w : ℤ) : Poly :=
  ∑ M ∈ candidatesAt G a w, ∑ ν ∈ Graph.cells td M,
    (-1 : Poly)^ν.numLevels.val * (-Polynomial.X)^M.card

theorem endpoint_sum (h : td.RootValid G t) (hm : IsMatching G M) :
    (∑ ν ∈ Graph.cells td M, (-1 : Poly)^ν.numLevels.val * (-Polynomial.X)^M.card) =
    if IsUniquelyRestricted G M then (Polynomial.X : Poly)^M.card else 0 := by
  calc
    _ = (Graph.cellMass td M : Poly) * Polynomial.X^M.card := by
      rw [Graph.cellMass,Int.cast_sum,sum_mul]
      refine sum_congr rfl fun ν _ => ?_
      rw [Int.cast_pow,Int.cast_neg,Int.cast_one,pow_add,
        show -(Polynomial.X : Poly) = (-1 : Poly) * Polynomial.X by simp,mul_pow]
      ring
    _ = _ := by
      rw [Graph.cell_indicator h hm]
      split <;> simp

theorem polynomial_eq (h : td.RootValid G t) (a : Input V) (w : ℤ) :
    polynomialAt td G a w = ∑ M ∈ uniqueAt G a w, (Polynomial.X : Poly)^M.card := by
  rw [polynomialAt,uniqueAt,sum_filter]
  refine sum_congr rfl fun M hm => endpoint_sum h ?_
  exact (mem_filter.mp (mem_filter.mp hm).1).2.1

theorem polynomial_coeff (h : td.RootValid G t) (a : Input V) (w : ℤ) (i : ℕ) :
    (polynomialAt td G a w).coeff i =
      (((uniqueAt G a w).filter (fun M => M.card = i)).card : ℤ) := by
  rw [polynomial_eq h,Polynomial.finsetSum_coeff]
  calc
    _ = ∑ M ∈ uniqueAt G a w, if M.card = i then (1 : ℤ) else 0 := by
      refine sum_congr rfl fun M _ => ?_
      by_cases e : M.card = i
      · simp [Polynomial.coeff_X_pow,e]
      · simp [Polynomial.coeff_X_pow,e,Ne.symm e]
    _ = _ := by rw [← sum_filter]; simp

theorem polynomial_ne (h : td.RootValid G t) (a : Input V) (w : ℤ)
    (existsM : (uniqueAt G a w).Nonempty) : polynomialAt td G a w ≠ 0 := by
  obtain ⟨M,hM⟩ := existsM
  have pos : 0 < ((uniqueAt G a w).filter (fun N => N.card = M.card)).card :=
    card_pos.mpr ⟨M,mem_filter.mpr ⟨hM,rfl⟩⟩
  intro zero
  have eq := polynomial_coeff h a w M.card
  rw [zero,Polynomial.coeff_zero] at eq
  omega

end
end URMForestLift.Reduction.Summary.Bits.Program
#print axioms URMForestLift.Reduction.Summary.Bits.Program.endpoint_sum
#print axioms URMForestLift.Reduction.Summary.Bits.Program.polynomial_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.polynomial_coeff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.polynomial_ne
