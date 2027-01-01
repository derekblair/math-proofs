import MathProofs.HasseJump.ExpressionExteriorTime
import MathProofs.HasseJump.MarkCost

/-! # Generating all intervals of one vertex ordering

Take a prefix and then a reversed suffix of that prefix. Passing through
a set restores the original numbering in every resulting support.
-/

namespace HasseJump.Clique.Search.Exterior
open HasseTreedepth Param Slots.Syntax
open Cuts.Numeric (Masks code)

def window (n : ℕ) (xs : List ℕ) (ij : ℕ × ℕ) :=
  Frontier.listing (List.range n) (((xs.take ij.1).reverse.take ij.2).toFinset)

def intervals (n : ℕ) (xs : List ℕ) : Masks :=
  let ends := List.range (xs.length+1)
  (ends ×ˢ ends).map (window n xs)

theorem interval_count (n : ℕ) (xs : List ℕ) :
    (intervals n xs).length = (xs.length+1)^2 := by
  simp only [intervals,List.length_map,List.length_product,List.length_range,pow_two]

theorem infix_mem (n : ℕ) (l xs r : List ℕ) :
    Frontier.listing (List.range n) xs.toFinset ∈ intervals n (l ++ xs ++ r) := by
  refine List.mem_map.mpr ⟨((l ++ xs).length,xs.length),List.mem_product.mpr
    ⟨List.mem_range.mpr ?_,List.mem_range.mpr ?_⟩,?_⟩
  · simp only [List.length_append]; omega
  · simp only [List.length_append]; omega
  · have rev : xs.reverse.toFinset = xs.toFinset := by ext; simp
    change Frontier.listing (List.range n)
      ((((l ++ xs ++ r).take (l ++ xs).length).reverse.take xs.length).toFinset) = _
    rw [List.take_left,List.reverse_append,← List.length_reverse (as := xs),List.take_left,rev]

variable {A : Type} [Code A] {M : CostModel}

theorem pts_intervals {N : A → ℕ} {X : A → List ℕ} (n : PTS M N) (xs : PTS M X) :
    PTS M fun a => intervals (N a) (X a) := by
  have ends := PTS.range' ((PTS.length' xs).add (PTS.const 1))
  refine PTS.map₂ (F := fun a => window (N a) (X a)) (PTS.product' ends ends) ?_
  have first := Frontier.pts_prefix (pts_up (β := ℕ × ℕ) xs) PTS.snd.fst'
  exact Frontier.pts_listing (pts_up (PTS.range' n))
    (Frontier.pts_prefix (Frontier.pts_reverse first) PTS.snd.snd')

theorem pts_leaves : PTS M Coded.leaves :=
  PTS.map₂ (F := fun _ (p : OpCode) => p.2.2)
    (PTS.filter₂ (P := fun _ (p : OpCode) => decide (p.1 = 1)) PTS.ident
      (PTS.eq' PTS.snd.fst' (PTS.const 1))) PTS.snd.snd'.snd'

end HasseJump.Clique.Search.Exterior
