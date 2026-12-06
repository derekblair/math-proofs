import Mathlib

namespace DirectArmLeft

/-- A marked hub followed by a directed arm leaves at most sixteen ordinary
outward vertices to divide between arm and a remote inward branch. -/
theorem stable_branch_margin (b i cap : ℤ)
    (hb : 1 ≤ b) (hi : 1 ≤ i) (hm : b+i ≤ 16)
    (hc : if b ≤ 2 then cap ≤ b else if b = 11 then cap ≤ 21 else cap ≤ 2*b-2) :
    cap - b + (i+1)/2 ≤ 14 := by
  split at hc
  · omega
  · split at hc <;> omega

/-- With a fixed left lane of width 2·mass−1 and at most depth intervening
core vertices, the feedback lower bound minus all core blockers gives an
exact integer deadline check for the left jobs. -/
theorem left_deadline (mass depth demand : ℤ)
    (h : 2*demand + depth ≤ 2*mass) :
    demand ≤ (2*mass-1-depth+1)/2 := by omega

/-- Every remote branch fits before the hub leaves when its depth/cap
surplus is at most the count of those leaves. -/
theorem prefix_before_hub
    (D M pre b i cap : ℤ)
    (hP : pre ≤ M) (hB : (i+1)/2 + cap - b ≤ D) :
    2*(pre + cap - b) + i ≤ 2*(D+M) := by omega

#print axioms stable_branch_margin
#print axioms left_deadline
#print axioms prefix_before_hub

end DirectArmLeft
