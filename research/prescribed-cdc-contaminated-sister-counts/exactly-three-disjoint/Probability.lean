import Std
namespace RareSisterBound

theorem denominator :
    4096*512 = 2097152 ∧ 1310720*8 = 2097152*5 := by decide

theorem strict_gap :
    5*32 < 21*8 := by decide

theorem marginal_cap_arithmetic (d0 d1 : Nat) :
    4 ≤ 1+d0 → d0 ≤ d1+1 → 3 ≤ d0 ∧ 2 ≤ d1 := by omega

theorem supported_runs (n : Nat) :
   4 ≤ 1+n → 3 ≤ n := by omega

#print axioms denominator
#print axioms strict_gap
#print axioms marginal_cap_arithmetic
#print axioms supported_runs
end RareSisterBound
