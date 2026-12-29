import URMReverseBankRead

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.ReverseBank
open Dense
open Forest.Stream.Returns (Head)
variable {w n m g : ℕ}

structure Result (d n m : ℕ) where
  bank : Output (Packed d m)
  tags : Head
  data : Head
  edges : Head
  scratch : Head
  paid : ℕ

/-- Traverse the reversed dense records. A single row supplies
the tag search and all five latches before the next test. -/
def fold (w n m g : ℕ) (t x e y : Head) (b : Columns (w+1) n m g) (a p : ℕ) :
    Result (w+1) n m :=
  if h : t.live = [] then ⟨⟨freeze b,a⟩,t,x,e,y,p+1⟩
  else
    let r := readRow (w+1) n t x
    let z := probe r.row.tag e y
    fold w n m g r.tags r.data z.source z.scratch (insertRow z.hit.value r.row b)
      (a+z.hit.gates+partitionCost (w+1) n m g) (p+1+r.paid+z.paid)
termination_by t.live.length
decreasing_by exact readRow_lt w n t x h

def spent (xs : List (PairData (w+1) n)) (es : List (Bus (w+1))) (f : List Bool) :=
  match xs with
  | [] => f
  | _::_ => (words es).reverse

theorem spent_le (xs : List (PairData (w+1) n)) (es : List (Bus (w+1))) (f : List Bool)
    (fit : f.length ≤ (words es).length) : (spent xs es f).length ≤ (words es).length := by
  cases xs <;> simp [spent,fit]

def ins (m g : ℕ) (es : List (Bus (w+1))) (xs : List (PairData (w+1) n)) :=
  saved m g (markRows es PairData.tag xs).value

theorem ins_cons (m g : ℕ) (es : List (Bus (w+1))) (x : PairData (w+1) n)
    (xs : List (PairData (w+1) n)) :
    ins m g es (x::xs) = insertRow (present es x.tag).value x (ins m g es xs) := by
  simp only [ins,markRows,saved_cons]

def gateFee (n m g : ℕ) (es : List (Bus (w+1))) :=
  es.length*(2*(w+1)+2)+partitionCost (w+1) n m g

def readFee (n : ℕ) (es : List (Bus (w+1))) := 1+3*((w+1)+width n)+perRow es

theorem fold_one (x : PairData (w+1) n) (es : List (Bus (w+1))) (t l s f u : List Bool)
    (fit : u.length ≤ (words es).length) (b : Columns (w+1) n m g) (a p : ℕ) :
    let i := List.ofFn x.tag
    let j := payload x
    let e := Motion.fresh (words es).reverse
    fold w n m g ⟨i.reverse ++ t,l⟩ ⟨j.reverse ++ s,f⟩ e ⟨[],u⟩ b a p =
      fold w n m g ⟨t,i ++ l⟩ ⟨s,j ++ f⟩ e ⟨[],(words es).reverse⟩
        (insertRow (present es x.tag).value x b) (a+gateFee n m g es) (p+readFee n es) := by
  have ne : (List.ofFn x.tag).reverse ++ t ≠ [] := by
    intro eq
    have len := congrArg List.length eq
    simp only [List.length_reverse,List.length_ofFn,List.length_append,List.length_nil] at len
    omega
  dsimp only
  rw [fold,dif_neg ne]
  simp only [readRow_eq,probe_eq x.tag es u fit,present_gates,gateFee,readFee,add_assoc]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.ReverseBank
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.ReverseBank.spent_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.ReverseBank.ins_cons
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.ReverseBank.fold_one
