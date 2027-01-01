import MathProofs.Erdos151.RamseyFloorExamples

/-! Positive controls for the order-23 exclusion and sharp floors at caps five and seven. -/
open Finset
namespace Erdos151.FloorExamples

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

theorem attained22 : ∃ G : SimpleGraph (Fin 22), Thin G univ 6 ∧ mass G univ = 2 * 60 :=
  witness (E := bitGraph 22
    [3180552, 2638852, 1442306, 852225, 75968, 140480, 21040, 37168,
     1065608, 2130244, 329762, 656401, 3932352, 3932208, 426306, 606849,
     1213464, 2181156, 29708, 47114, 78085, 143875]) (by decide +kernel)

theorem witness_of_checks {n e k : ℕ} {E : Fin n → Fin n → Bool}
    (edges : (∀ x, E x x = false) ∧ (∀ x y, E x y = E y x) ∧
      (∑ x, (univ.filter fun y => E x y = true).card) = 2 * e)
    (tri : ∀ x y z, E x y = true → E x z = true → E y z = false)
    (cap : capCheck E k (List.finRange n) = true) :
    ∃ G : SimpleGraph (Fin n), Thin G univ k ∧ mass G univ = 2 * e := by
  obtain ⟨loop,symm,total⟩ := edges
  let G : SimpleGraph (Fin n) := {
    Adj := fun x y => E x y = true
    symm := ⟨fun {x y} h => (symm x y) ▸ h⟩
    loopless := ⟨fun x => by simp [loop x]⟩ }
  refine ⟨G,⟨?_,?_⟩,?_⟩
  · intro x y z _ _ _ xy xz yz
    exact Bool.noConfusion ((tri x y z xy xz).symm.trans yz)
  · intro I _ ind
    exact cap_sound E cap (fun x _ => List.mem_finRange x)
      (fun _ u _ v => Bool.eq_false_iff.mpr (ind u v))
  · convert total using 1
    apply sum_congr rfl
    intro x _
    congr 1
    ext y
    simp [mem_neighbors,G]

theorem witness_seven {n e : ℕ} {E : Fin n → Fin n → Bool}
    (edges : (∀ x, E x x = false) ∧ (∀ x y, E x y = E y x) ∧
      (∑ x, (univ.filter fun y => E x y = true).card) = 2 * e)
    (tri : ∀ x y z, E x y = true → E x z = true → E y z = false)
    (cap : capCheck E 7 (List.finRange n) = true) :
    ∃ G : SimpleGraph (Fin n), Thin G univ 7 ∧ mass G univ = 2 * e :=
  witness_of_checks edges tri cap

/-- A four-regular witness for the bound in Thin.sixteen. -/
theorem attained16 : ∃ G : SimpleGraph (Fin 16), Thin G univ 5 ∧ mass G univ = 2 * 32 :=
  witness_of_checks (E := bitGraph 16
    [61440, 49728, 37024, 41232, 18952, 10500, 6274, 9284,
     17448, 5138, 2944, 1136, 581, 169, 275, 15]) (e := 32) (k := 5)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

def example25 := bitGraph 25
  [10494592, 15733056, 1067024, 2114592, 4456484, 8519704, 854018,
   5407745, 630786, 5345281, 8458376, 4235332, 656898, 264449, 12976140,
   10750848, 132928, 86176, 57424, 16781632, 16777862, 16809995,
   16796306, 16827427, 16252928]

theorem example25_edges :
    (∀ x, example25 x x = false) ∧ (∀ x y, example25 x y = example25 y x) ∧
    (∑ x, (univ.filter fun y => example25 x y = true).card) = 2 * 65 := by
  decide +kernel

theorem example25_triangles :
    ∀ x y z, example25 x y = true → example25 x z = true → example25 y z = false := by
  decide +kernel

theorem example25_cap : capCheck example25 7 (List.finRange 25) = true := by
  decide +kernel

theorem attained25 : ∃ G : SimpleGraph (Fin 25), Thin G univ 7 ∧ mass G univ = 2 * 65 :=
  witness_seven (E := example25) (e := 65) example25_edges example25_triangles example25_cap

def example26 := bitGraph 26
  [22020800, 2228484, 12845090, 1315088, 16845320, 17868804, 10571777,
   10585089, 25706506, 11018257, 30848, 4850736, 17335368, 4392480,
   296256, 4346016, 532688, 8693762, 17448972, 334592, 33554473, 33555138,
   33597445, 33686468, 33820977, 32505856]

theorem example26_edges :
    (∀ x, example26 x x = false) ∧ (∀ x y, example26 x y = example26 y x) ∧
    (∑ x, (univ.filter fun y => example26 x y = true).card) = 2 * 73 := by
  decide +kernel

theorem example26_triangles :
    ∀ x y z, example26 x y = true → example26 x z = true → example26 y z = false := by
  decide +kernel

theorem example26_cap : capCheck example26 7 (List.finRange 26) = true := by
  decide +kernel

theorem attained26 : ∃ G : SimpleGraph (Fin 26), Thin G univ 7 ∧ mass G univ = 2 * 73 :=
  witness_seven (E := example26) (e := 73) example26_edges example26_triangles example26_cap

end Erdos151.FloorExamples
