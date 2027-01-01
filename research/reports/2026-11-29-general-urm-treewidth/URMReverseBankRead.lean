import URMReverseBank

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.ReverseBank
open Dense Linker.Producer
open Forest.Stream.Returns (Head)
open Forest.Stream.OperandTape (getWord getWord_eq getWord_shorter)
variable {d n w m g : ℕ}

def width (n : ℕ) := (2+(n+1))+2

def payload (a : PairData d n) := (pairFields n).write (a.socket,a.force,a.permit)

def names (rs : List (PairData d n)) := words (rs.map PairData.tag)
def fields (rs : List (PairData d n)) := rs.flatMap payload

theorem payload_length (a : PairData d n) : (payload a).length = width n := by
  simp only [payload,pairFields,Sequential.record,List.length_ofFn,width]

theorem lengths (rs : List (PairData d n)) :
    (names rs).length = rs.length*d ∧ (fields rs).length = rs.length*width n := by
  constructor
  · rw [names,words_length,List.length_map]
  · induction rs with
    | nil => simp [fields]
    | cons a rs ih =>
      simp only [fields,List.flatMap_cons,List.length_append,payload_length,
        List.length_cons,Nat.succ_mul] at ih ⊢
      omega

structure RowRead (d n : ℕ) where
  row : PairData d n
  tags : Head
  data : Head
  paid : ℕ

def readRow (d n : ℕ) (t x : Head) : RowRead d n :=
  let a := getWord d t.live t.free [] 0
  let b := getWord (width n) x.live x.free [] 0
  let e := Sequential.pull d a.bits
  let z := (pairFields n).read b.bits
  ⟨⟨e.value,z.value.1,z.value.2.1,z.value.2.2⟩,a.pos,b.pos,a.cost+b.cost+e.reads+z.reads⟩

theorem readRow_eq (a : PairData d n) (t f s g : List Bool) :
    let u := List.ofFn a.tag
    let v := payload a
    readRow d n ⟨u.reverse ++ t,f⟩ ⟨v.reverse ++ s,g⟩ =
      ⟨a,⟨t,u ++ f⟩,⟨s,v ++ g⟩,3*(d+width n)⟩ := by
  have i := getWord_eq (List.ofFn a.tag).reverse t f [] 0
  have j := getWord_eq (payload a).reverse s g [] 0
  have e := Sequential.pull_spec d a.tag []
  have z := (pairFields n).correct (a.socket,a.force,a.permit) []
  change (pairFields n).read (payload a ++ []) =
    ⟨(a.socket,a.force,a.permit),[],(payload a).length⟩ at z
  simp only [List.length_reverse,List.length_ofFn,payload_length,List.reverse_reverse,
    zero_add,List.append_nil] at i j e z
  simp only [readRow,i,j,e,z]
  rw [show 2*d+2*width n+d+width n = 3*(d+width n) by omega]

theorem readRow_lt (w n : ℕ) (t x : Head) (go : t.live ≠ []) :
    (readRow (w+1) n t x).tags.live.length < t.live.length := by
  obtain ⟨l,f⟩ := t
  cases l with
  | nil => exact (go rfl).elim
  | cons b l => exact Nat.lt_succ_of_le (getWord_shorter w l (b::f) [b] 2)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.ReverseBank
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.ReverseBank.payload_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.ReverseBank.lengths
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.ReverseBank.readRow_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.ReverseBank.readRow_lt
