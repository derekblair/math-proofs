import HasseDivideActions
import HasseWordFlow

/-! In the leading rows of one divided by one the remainder stays zero.
The only nonzero divisor bit comes first in a forward scan and last in
a rewind. Every interior column reads two zeros and writes two zeros. -/
namespace HasseCounting.Stack.Replay.Columns
set_option maxHeartbeats 1000000

private theorem padded (w : ℕ) (y z : List Bool) :
    forward (List.replicate w false ++ y) (List.replicate w false ++ z)
      (List.replicate w false ++ z) = List.replicate w 793 ++ forward y z z := by
  induction w with
  | zero => rfl
  | succ w ih =>
    simp only [List.replicate_succ,List.cons_append,forward,ih] <;> rfl

private def unitPair (w last : ℕ) :=
  ([cell true false false] ++ (List.replicate w 793 ++ [last])) ++
    (List.replicate w 793 ++ [cell true false false,5])

private theorem reverse_one (w : ℕ) :
    (bits (w+1) 1).reverse = List.replicate w false ++ [true] := by
  change (true :: bits w 0).reverse = _
  rw [Arith.bits_zero,List.reverse_cons,List.reverse_replicate]

private theorem unit_scan (w last : ℕ) :
    scanWords (bits (w+1) 1) (bits (w+1) 0) (bits (w+1) 0) last = unitPair w last := by
  have plain : forward (List.replicate w false) (List.replicate w false)
      (List.replicate w false) = List.replicate w 793 := by
    simpa [forward] using padded w [] []
  have up : forward (bits (w+1) 1) (bits (w+1) 0) (bits (w+1) 0) =
      cell true false false :: List.replicate w 793 := by
    change cell true false false :: forward (bits w 0) (bits w 0) (bits w 0) = _
    rw [Arith.bits_zero,plain]
  have zero : (bits (w+1) 0).reverse = List.replicate w false ++ [false] := by
    rw [Arith.bits_zero,List.reverse_replicate,List.replicate_succ']
  rw [scanWords,up,reverse_one,zero,padded]
  simp only [unitPair,forward,List.append_assoc,List.cons_append,List.nil_append]

private def unitRow (w : ℕ) :=
  [dispatchWord false] ++ (unitPair w (verdict false) ++ unitPair w 5)

private theorem unit_step (w : ℕ) (x : List Bool) :
    divWords (false :: x) (bits (w+1) 1) (bits (w+1) 0) =
      unitRow w ++ divWords x (bits (w+1) 1) (bits (w+1) 0) := by
  have trial : trialBit false (bits (w+1) 1) (bits (w+1) 0) = false := by
    change decide (value (true :: bits w 0) ≤ 0 + 2*value (bits (w+1) 0)) = false
    simp [value,bit,value_bits]
  have rem : subRow false false (bits (w+1) 1) (bits (w+1) 0) = bits (w+1) 0 := by
    simp [subRow,bit,bits_length,value_bits]
  simp only [divWords,trial,rem,unit_scan,unitRow,List.cons_append,List.nil_append]

private theorem unit_length (w : ℕ) : (unitRow w).length = 4*(w+1)+5 := by
  simp only [unitRow,unitPair,List.length_append,List.length_replicate,List.length_cons,
    List.length_nil]
  omega

private theorem leading_row (w i n j : ℕ) (row : i < n) (inside : j < 4*(w+1)+5) :
    (divWords (List.replicate n false ++ [true]) (bits (w+1) 1)
      (bits (w+1) 0))[i*(4*(w+1)+5)+j]? = (unitRow w)[j]? := by
  induction i generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [List.replicate_succ,List.cons_append,unit_step,Nat.zero_mul,Nat.zero_add,
        List.getElem?_append_left (by rw [unit_length]; exact inside)]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [List.replicate_succ,List.cons_append,unit_step,Nat.succ_mul,
        List.getElem?_append_right (by rw [unit_length]; omega),unit_length,
        show i*(4*(w+1)+5)+(4*(w+1)+5)+j-(4*(w+1)+5) = i*(4*(w+1)+5)+j by omega]
      exact ih n (by omega)

/-- Scan zero compares and scan three rewinds after subtraction. The
column number is measured in execution order on each scan. -/
theorem unit_div_word (w i scan col : ℕ) (row : i < w) (pass : scan = 0 ∨ scan = 3)
    (lo : 1 ≤ col) (hi : col < w) :
    (divWords (bits (w+1) 1).reverse (bits (w+1) 1)
      (bits (w+1) 0))[i*(4*(w+1)+5)+1+scan*((w+1)+1)+col]? = some 793 := by
  have inside : 1+scan*((w+1)+1)+col < 4*(w+1)+5 := by
    rcases pass with rfl|rfl <;> omega
  rw [reverse_one,show i*(4*(w+1)+5)+1+scan*((w+1)+1)+col =
    i*(4*(w+1)+5)+(1+scan*((w+1)+1)+col) by omega,leading_row w i w _ row inside]
  rcases pass with rfl|rfl <;>
    simp only [unitRow,unitPair,List.getElem?_append,List.getElem?_replicate,
      List.length_append,List.length_replicate,List.length_cons,List.length_nil] <;>
    split_ifs <;> first | rfl | omega

end HasseCounting.Stack.Replay.Columns
