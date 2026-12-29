import URMEndpointTape

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Endpoints
open Forest.Stream.Returns (Head)
open Forest.Stream.OperandTape (getWord getWord_eq getWord_shorter)
open Sequential (pull_spec)

abbrev Pair (k : ℕ) := Bus (k+1) × Bus (k+1)

def pop (k : ℕ) (x : Head) : Pair k × Head × ℕ :=
  let z := getWord (k+1+(k+1)) x.live x.free [] 0
  let a := Sequential.pull (k+1) z.bits
  let b := Sequential.pull (k+1) a.rest
  ((a.value,b.value),z.pos,z.cost+a.reads+b.reads)

theorem pop_eq {k : ℕ} (e : Pair k) (s f : List Bool) :
    pop k ⟨(bits e).reverse ++ s,f⟩ = (e,⟨s,bits e ++ f⟩,3*(bits e).length) := by
  have r := getWord_eq (bits e).reverse s f [] 0
  simp only [List.length_reverse,bits_length,List.reverse_reverse,List.append_nil,zero_add] at r
  have second := pull_spec (k+1) e.2 []
  rw [List.append_nil] at second
  simp only [pop,r,bits_length]
  simp only [bits,pull_spec,second,Prod.mk.eta]
  rw [show 2*(k+1+(k+1))+(k+1)+(k+1) = 3*(k+1+(k+1)) by omega]

theorem pop_lt (k : ℕ) (x : Head) (h : x.live ≠ []) :
    (pop k x).2.1.live.length < x.live.length := by
  obtain ⟨l,f⟩ := x
  cases l with
  | nil => exact (h rfl).elim
  | cons a l =>
    exact Nat.lt_succ_of_le (getWord_shorter (k+1+k) l (a::f) [a] 2)

/-- Popping one complete record restores both words in forward
order. Prepending each returned pair restores preorder. The list
and decoding registers are still typed at the linker boundary. -/
def read (k : ℕ) (x : Head) (acc : List (Pair k)) (p : ℕ) : List (Pair k) × Head × ℕ :=
  if h : x.live = [] then (acc,x,p+1)
  else
    let z := pop k x
    read k z.2.1 (z.1::acc) (p+1+z.2.2)
termination_by x.live.length
decreasing_by exact pop_lt k x h

theorem read_one {k : ℕ} (e : Pair k) (s f : List Bool) (acc : List (Pair k)) (p : ℕ) :
    read k ⟨(bits e).reverse ++ s,f⟩ acc p =
      read k ⟨s,bits e ++ f⟩ (e::acc) (p+1+3*(bits e).length) := by
  have ne : (bits e).reverse ++ s ≠ [] := by
    intro eq
    have len := congrArg List.length eq
    simp only [List.length_append,List.length_reverse,bits_length,List.length_nil] at len
    omega
  rw [read,dif_neg ne]
  simp only [pop_eq]

theorem read_prefix {k : ℕ} (ps : List (Pair k)) (s f : List Bool) (acc : List (Pair k)) (p : ℕ) :
    read k ⟨(stream ps).reverse ++ s,f⟩ acc p =
      read k ⟨s,stream ps ++ f⟩ (ps ++ acc) (p+ps.length+3*(stream ps).length) := by
  induction ps generalizing s with
  | nil => simp [stream]
  | cons e ps ih =>
    have eq : stream (e::ps) = bits e ++ stream ps := by simp only [stream,List.flatMap_cons]
    rw [eq,List.reverse_append,List.append_assoc,ih,read_one,List.append_assoc,List.cons_append,
      List.length_cons,List.length_append]
    rw [show p+ps.length+3*(stream ps).length+1+3*(bits e).length =
      p+(ps.length+1)+3*((bits e).length+(stream ps).length) by omega]

def price {k : ℕ} (ps : List (Pair k)) := 5*(stream ps).length+ps.length+1

theorem read_eq {k : ℕ} (ps : List (Pair k)) :
    read k (Motion.fresh (stream ps).reverse) [] (2*(stream ps).length) =
      (ps,⟨[],stream ps⟩,price ps) := by
  have r := read_prefix ps [] [] [] (2*(stream ps).length)
  simp only [List.append_nil] at r
  unfold Motion.fresh
  rw [r,read,dif_pos rfl,price]
  rw [show 2*(stream ps).length+ps.length+3*(stream ps).length+1 =
    5*(stream ps).length+ps.length+1 by omega]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Endpoints
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Endpoints.pop_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Endpoints.pop_lt
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Endpoints.read_one
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Endpoints.read_prefix
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Endpoints.read_eq
