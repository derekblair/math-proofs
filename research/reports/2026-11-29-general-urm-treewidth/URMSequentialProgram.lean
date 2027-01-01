import URMSequentialSweep

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential
open Routing
variable {n m : ℕ}

theorem split_bits (d e : ℕ) (x : Bus (d+e)) (s : List Bool) :
    List.ofFn x ++ s =
      List.ofFn (front d e x) ++ (List.ofFn (back d e x) ++ s) := by
  have eq : concatenate (front d e x) (back d e x) = x := by
    funext i
    unfold concatenate
    split
    · rfl
    · unfold back
      apply congrArg x
      apply Fin.ext
      change d + (i.val-d) = i.val
      omega
  rw [← List.append_assoc,← Assembly.list_concat,eq]

/-- After a prefix the next block begins at rest. Registers are only
present as bits, newest first. -/
structure Pass where
  stack : List Bool
  rest : List Bool
  gates : ℕ
  reads : ℕ
  writes : ℕ

def advance (n m j : ℕ) (b : List Bool) (u : Pass) : Pass :=
  let w := fetch (blockLayout n m j) u.rest
  let z := issueBlock b u.stack w.value
  let t := emit u.stack (record (cellLayout n m) z.out.value)
  ⟨t.1,w.rest,u.gates+z.out.gates,u.reads+w.reads+z.reads,u.writes+t.2⟩

def executeList (n m : ℕ) (b t : List Bool) : ℕ → Pass
  | 0 => ⟨[],t,0,0,0⟩
  | j+1 => advance n m j b (executeList n m b t j)

def prefixReads (n m : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => prefixReads n m j + blockBits n m j +
      (3*bankSize n m + 2*j*cellBits n m)

def expected (b : Bank n m) (j : ℕ) (t : Bus (codeBits n m j)) (s : List Bool) : Pass :=
  let z := steps b j t
  ⟨frames (cellLayout n m) z.value,s,z.gates,prefixReads n m j,j*cellBits n m⟩

theorem record_length {α : Type} {d : ℕ} (p : Layout α d) (x : α) :
    (record p x).length = d := by simp [record]

theorem advance_spec (b : Bank n m) (j : ℕ) (t : Bus (codeBits n m (j+1)))
    (s : List Bool) :
    advance n m j (frames (socketLayout n) b)
      (expected b j (front (codeBits n m j) (blockBits n m j) t)
        (List.ofFn (back (codeBits n m j) (blockBits n m j) t) ++ s)) =
      expected b (j+1) t s := by
  simp only [advance,expected,fetch_bits,issueBlock_spec,emit_spec,record_length,
    steps,frames_push,prefixReads,Nat.succ_mul]

/-- The suffix is arbitrary. In particular no second program or output
pin following the prefix is examined by any instruction in it. -/
theorem executeList_spec (b : Bank n m) (j : ℕ) (t : Bus (codeBits n m j))
    (s : List Bool) :
    executeList n m (frames (socketLayout n) b) (List.ofFn t ++ s) j =
      expected b j t s := by
  induction j generalizing s with
  | zero =>
    have empty : List.ofFn t = [] := by
      change Bus 0 at t
      simp
    rw [empty,List.nil_append]
    have nil : frames (cellLayout n m) (Fin.elim0 : Store n m 0) = [] := by
      apply List.eq_nil_of_length_eq_zero
      rw [frames_length,zero_mul]
    simp only [executeList,expected,steps,prefixReads,zero_mul,nil]
  | succ j ih =>
    rw [executeList,split_bits (codeBits n m j) (blockBits n m j) t s,ih]
    exact advance_spec b j t s

theorem stack_size (b : Bank n m) (j : ℕ) (t : Bus (codeBits n m j))
    (s : List Bool) :
    (executeList n m (frames (socketLayout n) b) (List.ofFn t ++ s) j).stack.length =
      j*cellBits n m := by
  rw [executeList_spec,expected]
  exact frames_length _ _

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.split_bits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.record_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.advance_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.executeList_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.stack_size
