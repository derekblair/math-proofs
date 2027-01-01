import MathProofs.HasseJump.BagLeafInteriorDepth

/-! # A finite reference alphabet for the outgoing record

The full product of the two ordered successor lists is deliberate.
This construction needs no choice of order on finite sets of trees.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior
open Finset Slack

variable {n d : ℕ} {c : Config n} {h : Head n}

def areas (n : ℕ) := (List.finRange n).sublists.map List.toFinset

theorem mem_areas (S : Area n) : S ∈ areas n := by
  refine List.mem_map.mpr ⟨(List.finRange n).filter (fun i => decide (i ∈ S)),
    List.mem_sublists.mpr (List.filter_sublist),?_⟩
  ext x
  simp

def tips (c : Config n) :=
  (areas n).flatMap fun C => ((loads (c.price C) (c.cap-C.card)).sort (· ≤ ·)).map (Head.tip C)

def branches (c : Config n) (kids : List (Head n)) :=
  (areas n).flatMap fun C =>
    ((sparse (c.price C) (c.cap-C.card)).sort (· ≤ ·)).flatMap fun w =>
      kids.flatMap fun l => kids.map fun r => Head.fork C w l.target r.target

def alphabet (c : Config n) : ℕ → List (Head n)
  | 0 => tips c
  | k+1 => tips c ++ branches c (alphabet c k)

theorem mem_alphabet (m : Layer c d h) : h ∈ alphabet c d := by
  induction m with
  | @tip j C i ok =>
    have hit : Head.tip C i ∈ tips c :=
      List.mem_flatMap.mpr ⟨C,mem_areas _,List.mem_map.mpr ⟨i,(mem_sort _).mpr ok.2,rfl⟩⟩
    cases j with
    | zero => exact hit
    | succ => exact List.mem_append_left _ hit
  | @fork j C w p q ok _ _ l r =>
    rw [alphabet]
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨C,mem_areas _,
      List.mem_flatMap.mpr ⟨w,(mem_sort _).mpr ok.2,List.mem_flatMap.mpr
        ⟨p,l,List.mem_map.mpr ⟨q,r,rfl⟩⟩⟩⟩)

end HasseJump.Frontier.Detour.Leaf.Port.Interior
