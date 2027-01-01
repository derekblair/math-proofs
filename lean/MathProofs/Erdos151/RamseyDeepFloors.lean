import MathProofs.Erdos151.RamseySpokes26
import MathProofs.Erdos151.RamseyEarlierFloors
import MathProofs.Erdos151.RamseyActiveInputs

/-! The order-26 floor increases by one for the nonneighbors of
a vertex of degree at least five at cap eight. Apply this only
where the ambient order guarantees that degree. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

open ActiveCuts ActiveCuts.RowMasks.CutSearch.PackedCuts

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v : V}

theorem Thin.cut26_at_five (h : Thin G S 8) (m : v ∈ S)
    (n : (dual G S v).card = 26) (d : 5 ≤ (neighborsIn G S v).card) :
    148 ≤ mass G (dual G S v) := by
  have low := floor26 (h.away m) n
  obtain ⟨_,even⟩ := mass_even G (dual G S v)
  by_contra! small
  obtain ⟨g,i,f,r⟩ := covered26_73 (h.away m) n (by omega)
  exact (not_lt_of_ge d) (r.spoke_bound h m (List.all_eq_true.mp spokes26_73 g i))

namespace DeepFloors
open FloorCascade

def base (n : ℕ) :=
  if n = 22 then 42 else if n = 23 then 49 else if n = 24 then 56 else ActiveCuts.seven n

def raised (n : ℕ) := if n = 26 then 74 else base n

theorem base_floor (h : Thin G S 7) : 2 * base S.card ≤ mass G S := by
  unfold base
  split_ifs with a b c
  · exact sevenAt22 h a
  · exact sevenAt23 h b
  · exact sevenAt24 h c
  exact (active_inputs (V := V)).lowerSeven h

theorem raised_floor (h : Thin G S 8) (n : 32 ≤ S.card) (m : v ∈ S) :
    2 * raised (dual G S v).card ≤ mass G (dual G S v) := by
  unfold raised
  split
  next q =>
    have := dual_size (G := G) m
    exact h.cut26_at_five m q (by omega)
  exact base_floor (h.away m)

def early : List Line :=
  [⟨27,59,2,108⟩, ⟨28,67,6,104⟩, ⟨29,75,8,108⟩, ⟨30,84,8,122⟩, ⟨31,92,12,112⟩]

def late : List Line :=
  [⟨32,103,9,147⟩, ⟨33,114,12,144⟩, ⟨34,126,12,162⟩, ⟨35,137,17,140⟩]

def upper : List Line :=
  [⟨36,113,10,162⟩, ⟨37,123,9,185⟩, ⟨38,133,13,174⟩, ⟨39,144,14,184⟩,
   ⟨40,155,13,208⟩, ⟨41,169,12,238⟩, ⟨42,182,15,233⟩]

def eightFloor (n : ℕ) := if 32 ≤ n then bound 8 late n else bound 8 early n

set_option maxHeartbeats 4000000

theorem eight_floor (h : Thin G S 8) : 2 * eightFloor S.card ≤ mass G S := by
  unfold eightFloor
  split
  next n =>
    exact FloorCascade.lift (k := 7) (f := raised) (rows := late)
      h (by decide) (fun _ m => raised_floor h n m)
      (by decide +kernel)
  exact FloorCascade.lift (k := 7) (f := base) (rows := early)
    h (by decide) (fun _ m => base_floor (h.away m))
    (by decide +kernel)

theorem nine_floor (h : Thin G S 9) : 2 * bound 9 upper S.card ≤ mass G S :=
  FloorCascade.lift (k := 8) (f := eightFloor) (rows := upper)
    h (by decide) (fun _ m => eight_floor (h.away m))
    (by decide +kernel)

end DeepFloors

theorem Thin.bound126 (h : Thin G S 8) (n : S.card = 34) : 252 ≤ mass G S := by
  have t := DeepFloors.eight_floor h
  rw [n] at t
  exact t

theorem Thin.bound169 (h : Thin G S 9) (n : S.card = 41) : 338 ≤ mass G S := by
  have t := DeepFloors.nine_floor h
  rw [n] at t
  exact t

end Erdos151
