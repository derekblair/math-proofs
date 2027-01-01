import URMPostorderShapes

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape

open Finset
variable {p : ℕ}

theorem choices_length {α β : Type} (xs : List α) (f : α → List β) (k : ℕ)
    (h : ∀ x ∈ xs, (f x).length = k) : (xs.flatMap f).length = xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy)),List.length_cons,Nat.succ_mul,add_comm]

theorem forks_length (ls rs : List (Shape (BitVec p))) :
    (ls.flatMap fun l => rs.map (fork l)).length = ls.length * rs.length :=
  choices_length ls (fun l => rs.map (fork l)) rs.length (fun l _ => List.length_map (fork l))

theorem splits_length {α : Type} (n : ℕ) (f : ℕ → List α) :
    ((List.range n).flatMap f).length = ∑ i ∈ range n, (f i).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.length_append,ih,sum_range_succ]
    simp

/-- The prefix splits give the Catalan recurrence. Each edge
independently contributes two leaf orientations. -/
theorem brackets_length (n : ℕ) (es : List (Sym2 (BitVec p))) (fuel : es.length < n) :
    (brackets n es).length = 2^es.length * catalan (es.length-1) := by
  induction n generalizing es with
  | zero => omega
  | succ n ih =>
    rw [brackets,List.length_append,splits_length]
    cases es with
    | nil => simp [atoms]
    | cons a ys =>
      cases ys with
      | nil => simp [atoms]
      | cons b xs =>
        have len : (a :: b :: xs).length = xs.length+2 := rfl
        rw [len,show xs.length+2-1 = xs.length+1 by omega,
          show (atoms (a :: b :: xs)).length = 0 by rfl,zero_add,
          catalan_succ',Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => catalan i * catalan j) xs.length,mul_sum]
        apply sum_congr rfl
        intro i hi
        rw [mem_range] at hi
        let es := a :: b :: xs
        have hl : (es.take (i+1)).length = i+1 := by
          rw [List.length_take,min_eq_left (by unfold es; omega)]
        have hr : (es.drop (i+1)).length = xs.length-i+1 := by
          rw [List.length_drop]
          unfold es
          omega
        have l := ih (es.take (i+1)) (by omega)
        have r := ih (es.drop (i+1)) (by omega)
        rw [hl,Nat.add_sub_cancel] at l
        rw [hr,Nat.add_sub_cancel] at r
        rw [forks_length,l,r]
        rw [mul_mul_mul_comm,← pow_add,show i+1+(xs.length-i+1) = xs.length+2 by omega]

/-- This counts list entries with multiplicities, even on malformed
input. The empty graph has exactly one candidate. -/
theorem candidates_length (es : List (Sym2 (BitVec p))) :
    (candidates es).length =
      Nat.factorial es.length * (2^es.length * catalan (es.length-1)) := by
  unfold candidates
  rw [← List.length_permutations]
  apply choices_length
  intro xs hx
  have eq := (List.mem_permutations.mp hx).length_eq
  rw [brackets_length (es.length+1) xs (by omega),eq]

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.choices_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.forks_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.splits_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.brackets_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.candidates_length
