import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

namespace SparseC4Partition

inductive Tier where
  | H | M | L
  deriving DecidableEq, Repr

open Tier

/-- Unordered pair containing exactly the two specified labels (allowing equality). -/
def pair (a b p q : Tier) : Bool :=
  (a == p && b == q) || (a == q && b == p)

/-- Every nonhigh vertex is in U. -/
def inU (a : Tier) : Bool := a != H

/-- Contribution from the unordered endpoint diagonal (a,c), with centers (b,d).
The factors arise from the two possible qualifying diagonals of an all-H cycle,
or, for an opposite-U center pair, of an entirely-U cycle. -/
def allHDiag (a b c d : Tier) : ℚ :=
  if a == H && b == H && c == H && d == H then 1/2 else 0

def oppositeUDiag (a b c d : Tier) : ℚ :=
  if inU b && inU d then (if inU a && inU c then 1/2 else 1) else 0

def threeHDiag (a b c d : Tier) : ℚ :=
  if a == H && c == H && (inU b != inU d) then 1 else 0

/-- Endpoints H–M; centers H–L or H–M. Only the latter can contribute on
both diagonals. -/
def adjacentHMediumDiag (a b c d : Tier) : ℚ :=
  if pair a c H M then
    (if pair b d H L then 1 else if pair b d H M then 1/2 else 0)
  else 0

/-- The edge from cyclic position a to b is the unique unordered L–L edge of
a cycle with two adjacent H and two adjacent L. Its fixed endpoint order
does not produce a second incidence. -/
def adjacentHTinyEdge (a b c d : Tier) : ℚ :=
  if a == L && b == L && c == H && d == H then 1 else 0

def allH (a b c d : Tier) : ℚ :=
  allHDiag a b c d + allHDiag b c d a

def oppositeU (a b c d : Tier) : ℚ :=
  oppositeUDiag a b c d + oppositeUDiag b c d a

def threeH (a b c d : Tier) : ℚ :=
  threeHDiag a b c d + threeHDiag b c d a

def adjacentHMedium (a b c d : Tier) : ℚ :=
  adjacentHMediumDiag a b c d + adjacentHMediumDiag b c d a

def adjacentHTiny (a b c d : Tier) : ℚ :=
  adjacentHTinyEdge a b c d + adjacentHTinyEdge b c d a +
    adjacentHTinyEdge c d a b + adjacentHTinyEdge d a b c

/-- Exact coefficient vector: every cyclic label word selects one and only
one of the five cases and contributes coefficient 1 in that case. -/
theorem exact_partition (a b c d : Tier) :
    let v := (allH a b c d, oppositeU a b c d, threeH a b c d,
      adjacentHMedium a b c d, adjacentHTiny a b c d)
    v = (1,0,0,0,0) ∨ v = (0,1,0,0,0) ∨ v = (0,0,1,0,0) ∨
      v = (0,0,0,1,0) ∨ v = (0,0,0,0,1) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [allH, oppositeU, threeH, adjacentHMedium, adjacentHTiny,
      allHDiag, oppositeUDiag, threeHDiag, adjacentHMediumDiag, adjacentHTinyEdge,
      pair, inU] <;> decide

/-- Actual signed cycle-weight identity (all four edge weights arbitrary,
including zero). -/
theorem weighted_cycle (a b c d : Tier) (w₀ w₁ w₂ w₃ : ℚ) :
    let w := w₀*w₁*w₂*w₃
    allH a b c d * w + oppositeU a b c d * w + threeH a b c d * w +
      adjacentHMedium a b c d * w + adjacentHTiny a b c d * w = w := by
  have h := exact_partition a b c d
  dsimp at h ⊢
  rcases h with h | h | h | h | h <;>
    have hh := (show _ ∧ _ ∧ _ ∧ _ ∧ _ by simpa only [Prod.mk.injEq] using h) <;>
    obtain ⟨ha,hb,hc,hd,he⟩ := hh <;>
    simp [ha,hb,hc,hd,he]

theorem quarter_turn (a b c d : Tier) :
    (allH a b c d, oppositeU a b c d, threeH a b c d,
      adjacentHMedium a b c d, adjacentHTiny a b c d) =
    (allH b c d a, oppositeU b c d a, threeH b c d a,
      adjacentHMedium b c d a, adjacentHTiny b c d a) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [allH, oppositeU, threeH, adjacentHMedium, adjacentHTiny,
      allHDiag, oppositeUDiag, threeHDiag, adjacentHMediumDiag, adjacentHTinyEdge,
      pair, inU] <;> decide

theorem reverse_word (a b c d : Tier) :
    (allH a b c d, oppositeU a b c d, threeH a b c d,
      adjacentHMedium a b c d, adjacentHTiny a b c d) =
    (allH a d c b, oppositeU a d c b, threeH a d c b,
      adjacentHMedium a d c b, adjacentHTiny a d c b) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [allH, oppositeU, threeH, adjacentHMedium, adjacentHTiny,
      allHDiag, oppositeUDiag, threeHDiag, adjacentHMediumDiag, adjacentHTinyEdge,
      pair, inU] <;> decide

example : adjacentHMediumDiag H H M M = 1/2 ∧
    adjacentHMediumDiag H M M H = 1/2 := by norm_num [adjacentHMediumDiag, pair]

example : adjacentHMediumDiag H H M L = 1 ∧
    adjacentHMediumDiag H M L H = 0 := by norm_num [adjacentHMediumDiag, pair]

end SparseC4Partition
