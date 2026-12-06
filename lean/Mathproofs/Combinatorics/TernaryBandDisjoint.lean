
import Std
namespace TernaryBands
def bit (p : Prop) [Decidable p] : Nat := if p then 1 else 0
def bad (lo hi a b c : Nat) : Nat :=
  bit (a < lo ∨ hi < a ∨ b < lo ∨ hi < b ∨ c < lo ∨ hi < c)
def disjointScore (lo hi a b c : Nat) : Nat :=
  bit (hi<a) + bit (hi<b) + bit (hi<c) +
  bit (a<lo ∧ b≤hi ∧ c≤hi) +
  bit (b<lo ∧ a≤hi ∧ c≤hi) +
  bit (c<lo ∧ a≤hi ∧ b≤hi)
theorem bad_eq_disjointScore (n lo hi a b c : Nat) (h : a+b+c=n)
    (hH : n < 2*(hi+1)) (hL : hi + 2*lo < n+2) :
    bad lo hi a b c = disjointScore lo hi a b c := by
  unfold bad disjointScore bit
  have aa : (a ≤ hi) ↔ ¬ hi<a := by omega
  have bb : (b ≤ hi) ↔ ¬ hi<b := by omega
  have cc : (c ≤ hi) ↔ ¬ hi<c := by omega
  by_cases ha : hi<a <;> by_cases hb : hi<b <;> by_cases hc : hi<c <;>
    by_cases la : a<lo <;> by_cases lb : b<lo <;> by_cases lc : c<lo <;>
    simp [aa,bb,cc,ha,hb,hc,la,lb,lc] <;> omega
theorem k7_bad_eq_disjointScore (i a b c : Nat) (hi : 4 ≤ i) (hi' : i ≤ 14)
    (h : a+b+c=22) : bad (8-i) (7+i) a b c = disjointScore (8-i) (7+i) a b c := by
  apply bad_eq_disjointScore 22 _ _ _ _ _ h <;> omega
end TernaryBands
#print axioms TernaryBands.bad_eq_disjointScore
#print axioms TernaryBands.k7_bad_eq_disjointScore

