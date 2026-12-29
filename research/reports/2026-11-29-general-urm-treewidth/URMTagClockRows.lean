import URMTagClockRow

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock
open Forest.TableTape Linker.Producer Routing
variable {d : ℕ}

def packed (xs : List (Bus d)) :=
  words ((triangle xs).map fun a => concatenate a.1 a.2)

theorem packed_cons (x : Bus d) (xs : List (Bus d)) :
    packed (x::xs) = stripe x (x::xs) ++ packed xs := by
  simp only [packed,triangle,List.map_append,List.map_map,Function.comp_def,
    stripe,words,List.flatMap_append]

def meter (d q H : ℕ) :=
  H*perPair d+q*(3*price d+2)+(price d+1)

/-- A complete row advances the left endpoint exactly once.
The two extra tests per row are the successful outer decrement
and the failed inner decrement. -/
theorem rows_eq (n : ℕ) (fit : n < 2^d) (x : Bus d) (s : List Bool) (p : ℕ) :
    rows (digits d n) x s p =
      ((packed (countWords n x).value).reverse ++ s,p+meter d n (count n)) := by
  induction n generalizing x s p with
  | zero =>
    have stop : (down (digits d 0)).value.2 ≠ true := by rw [down_zero]; decide
    rw [rows]
    simp only [dif_neg stop,if_neg stop]
    simp [packed,countWords,words,triangle,meter,count,add_assoc]
  | succ n ih =>
    have pass := congrArg Prod.snd (down_succ fit)
    change (down (digits d (n+1))).value.2 = true at pass
    rw [rows]
    simp only [dif_pos pass,if_pos pass]
    simp only [row_eq (n+1) fit,down_succ fit,up_eq,ih (by omega),
      countWords,packed_cons,List.reverse_append,List.append_assoc,meter,count]
    <;> congr 1 <;> ring

/-- Additional charge relative to the old grouped counter and
tag writes. Include a pop and latch for every header bit. -/
def excess (d q H : ℕ) :=
  3*d+(price d+1)*(H+2*q+1)+price d*H+CounterTape.extraCost d*q

theorem meter_eq (d q H : ℕ) :
    3*d+meter d q H = 2*(H*(d+d))+q*(5*d)+excess d q H := by
  unfold meter perPair excess price
  ring

theorem generate_eq (q : ℕ) (fit : q < 2^d) :
    rows (digits d q) (digits d 0) [] (3*d) =
      ((words (pairTags d q).value).reverse,2*(count q*(d+d))+q*(5*d)+excess d q (count q)) := by
  rw [rows_eq q fit,List.append_nil,meter_eq] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.packed_cons
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.rows_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.meter_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.generate_eq
