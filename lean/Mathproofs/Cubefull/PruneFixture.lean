import Mathlib
import Mathproofs.Cubefull.BoxCertificate

open scoped BigOperators

namespace CubefullSearch
namespace Prune64

/-- Zero-based checker call 64; keep only its positively weighted rows. -/
def A : Fin 7 → Fin 6 → ℚ := ![![(3 : ℚ), (4 : ℚ), (5 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (3 : ℚ), (4 : ℚ), (5 : ℚ)], ![(-1 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ), (1 : ℚ), (0 : ℚ)], ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ), (1 : ℚ)], ![((-1 : ℚ) / 6), ((-5 : ℚ) / 16), (-1 : ℚ), ((-1 : ℚ) / 6), ((-5 : ℚ) / 16), (-1 : ℚ)], ![((-1 : ℚ) / 3), (-1 : ℚ), ((-1 : ℚ) / 4), (0 : ℚ), (-1 : ℚ), ((-1 : ℚ) / 4)]]
def b : Fin 7 → ℚ := ![(-1 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), ((247 : ℚ) / 1000), ((247 : ℚ) / 1000)]
def y : Fin 7 → ℚ := ![(40 : ℚ), (36 : ℚ), (42 : ℚ), (59 : ℚ), (21 : ℚ), (162 : ℚ), (152 : ℚ)]

theorem infeasible :
    ¬ ∃ x : Fin 6 → ℚ,
      (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧
      (∀ i, (∑ j, A i j * x j) + b i ≤ 0) := by
  apply box_certificate A b y
  · intro i
    fin_cases i <;> norm_num [y]
  · norm_num [A, b, y, Fin.sum_univ_succ, min_def]

end Prune64
end CubefullSearch

#print axioms CubefullSearch.Prune64.infeasible
