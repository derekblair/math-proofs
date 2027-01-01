import MathProofs.HasseJump.BagLeafManyDirectory
import MathProofs.HasseJump.BagLeafManySize

/-! # One cubic charge per edge across the complete family of scans

Sum over the actual tuples of generated incoming roots. Count every
directory before deduplication, including repeated scripts giving the
same target and repeated slots naming the same subtree.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Many
open Finset Interior Interior.Edit Slack

variable {m n : ℕ}

def alphabet (c : Config n) := (heads c).map Head.target

def batches (input : Fin m → Config n) :=
  vectors m fun i => alphabet (input i)

theorem batch_weight (input : Fin m → Config n) :
    ((batches input).map fun s => ∏ i, (slots (s i)).length).sum =
      ∏ i, (choices (input i)).length := by
  rw [batches,vectors_sum _ (fun t => (slots t).length)]
  apply prod_congr rfl
  intro i _
  simp only [choices,List.length_flatMap,List.map_map,Function.comp_def,List.length_map,alphabet]

theorem count (U : Area n) (input : Fin m → Config n) (out : Config n) :
    ((batches input).map fun s => (directory U (alphabet out) s).length).sum =
      (masks U).length * (masks U).length * (heads out).length *
        ∏ i, (choices (input i)).length := by
  rw [← batch_weight]
  have a := scaled_sum (fun s : Fin m → Target n => ∏ i, (slots (s i)).length)
    (batches input) ((masks U).length * (masks U).length * (heads out).length) 1
  simp only [Nat.mul_one] at a
  simp only [directory_length,alphabet,List.length_map]
  exact a

theorem count_bound (U : Area n) (input : Fin m → Config n) (out : Config n)
    (cheap : ∀ i, Cheap (input i) (input i).outgoing.card)
    (price : Cheap out out.outgoing.card) :
    ((batches input).map fun s => (directory U (alphabet out) s).length).sum ≤
      2^(90*(U.card + cube out.outgoing + ∑ i, cube (input i).outgoing)) := by
  rw [count]
  exact directory_bound U input out cheap price

end HasseJump.Frontier.Detour.Leaf.Port.Many
