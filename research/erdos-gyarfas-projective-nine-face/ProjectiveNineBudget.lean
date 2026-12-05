import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

namespace ProjectiveNineBudget
def forced (d k : ℕ) : ℕ :=
  if k+7<d then 2 else if k+5<d then 1 else 0

theorem forty (d d5 d6 d7 d9 a b h l m n : ℕ)
    (low : 3 ≤ d) (high : d ≤ 18)
    (dSum : d = d5+d6+d7+d9)
    (hMax : d9=0 → d≤12)
    (h5 : 0<d5 → d≤14) (h6 : 0<d6 → d≤15) (h7 : 0<d7 → d≤16)
    (h5Small : d9=0 → 0<d5 → d≤10)
    (h6Small : d9=0 → 0<d6 → d≤11)
    (incidence : forced d 5*d5 + forced d 6*d6 + forced d 7*d7 ≤ 9*d9)
    (capA : 5*a≤4*d6) (capB7 : 2*b≤5*d7) (capB9 : 2*b≤7*d9)
    (capH : 2*b+2*h≤7*d9+9*m)
    (curvature : d5+a+b=d7+l+3*(d9+m)+6)
    (order : n+2=2*(d+a+b+h+l+m)) : n≤40 := by
  interval_cases d <;> norm_num [forced] at incidence <;> (first | omega | (by_cases z : d9=0 <;> (first | omega | (by_cases w : m=0 <;> (first | omega | (by_cases v : d7=0 <;> omega))))))

#print axioms forty
end ProjectiveNineBudget
