import URMTagClock

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock
open Forest.TableTape Linker.Producer Routing Dense
variable {d : ℕ}

def stripe (x : Bus d) (ys : List (Bus d)) :=
  words (ys.map fun y => concatenate x y)

def perPair (d : ℕ) := price d+1+2*(d+d)+price d

/-- Reference words need only appear in the specification. The
initial stack, accumulated price and both endpoints are arbitrary. -/
theorem row_eq (n : ℕ) (fit : n < 2^d) (x y : Bus d) (s : List Bool) (p : ℕ) :
    row (digits d n) x y s p =
      ((stripe x (countWords n y).value).reverse ++ s,p+n*perPair d+(price d+1)) := by
  induction n generalizing y s p with
  | zero =>
    have stop : (down (digits d 0)).value.2 ≠ true := by rw [down_zero]; decide
    rw [row]
    simp only [dif_neg stop,if_neg stop]
    simp [stripe,countWords,words,add_assoc]
  | succ n ih =>
    have pass := congrArg Prod.snd (down_succ fit)
    change (down (digits d (n+1))).value.2 = true at pass
    rw [row]
    simp only [dif_pos pass,if_pos pass]
    simp only [down_succ fit,up_eq,send_eq,List.length_ofFn,ih (by omega),
      countWords,stripe,List.map_cons,words,List.flatMap_cons,
      List.reverse_append,List.append_assoc,perPair]
    <;> congr 1 <;> ring

def count : ℕ → ℕ
  | 0 => 0
  | n+1 => n+1+count n

theorem triangle_length {α : Type} (xs : List α) :
    (triangle xs).length = count xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [triangle,List.length_append,List.length_map,ih,List.length_cons,count]

theorem clock_length (n : ℕ) (x : Bus d) : (countWords n x).value.length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [countWords,List.length_cons,ih]

theorem tags_length (d q : ℕ) : (pairTags d q).value.length = count q := by
  simp only [pairTags,List.length_map,triangle_length,clock_length]


theorem count_named (V : Type) [LinearOrder V] [Fintype V] :
    count (Fintype.card V) = (Dense.allPairs V).card := by
  rw [← tags_length (vertexLog V+1),tags_spec,List.length_map,Dense.ordered_length]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.row_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.triangle_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.clock_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.tags_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.count_named
