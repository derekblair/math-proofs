import Lean
namespace SixMarkPath

/-- In the hypothetical disjoint width-complement case, moving past
    the first positive left overflow gives small inner halves. -/
theorem crossing_small_halves (l f g : Nat)
    (smallL : l ≤ 512)
    (largeGraft : 512 < f) (disjoint : f+g ≤ 1024) :
    l ≤ 512 ∧ g ≤ 512 := by omega

def palette (u a : Nat) : Nat :=
  if u=2 then [0,2,1,3][a]! else [0,3,1,2][a]!

theorem mono_local_hues :
  ([2,3] : List Nat).all (fun u =>
    (List.range 4).all (fun a =>
      (List.range 4).all (fun b =>
        (palette u (a ^^^ b) == (palette u a ^^^ palette u b)) &&
        (palette u 1 == u) && ((u ^^^ 1) != 0)))) = true := by decide

def clip (c : Nat) : Nat := min c 4

theorem clipped_pin_update :
  (List.range 10).all (fun a =>
    (List.range 10).all (fun b =>
      [0,1].all (fun bit =>
        clip (min (clip a+bit) (clip b+2-bit)) ==
        clip (min (a+bit) (b+2-bit))))) = true := by decide

theorem cube_period_pair (d : Fin 4) :
    ((d.val &&& 1) ||| (d.val &&& 2)) = d.val := by
  revert d
  decide

#print axioms SixMarkPath.crossing_small_halves
#print axioms SixMarkPath.mono_local_hues
#print axioms SixMarkPath.clipped_pin_update
end SixMarkPath
