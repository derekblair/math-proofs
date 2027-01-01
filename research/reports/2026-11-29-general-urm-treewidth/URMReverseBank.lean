import URMEdgeTapeLink

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.ReverseBank
open Dense Routing Sequential
variable {w n m g d k : ℕ}

/-- Five columns at fixed capacities. The two mask columns and
the outside requirement column carry one bit per position. -/
structure Columns (w n m g : ℕ) where
  names : Fin m → Bus w
  sockets : Fin m → Bus (2+(n+1))
  force : Fin m → Bus 1
  permit : Fin m → Bus 1
  outside : Fin g → Bus 1

def area (w n m g : ℕ) := m*(w+(2+(n+1))+2)+g

def latch (h : Bool) (word : Bus d) (xs : Fin k → Bus d) : Fin k → Bus d :=
  fun i => (selectBus d h (shiftIn word xs i) (xs i)).value

def insertRow (h : Bool) (r : PairData w n) (x : Columns w n m g) : Columns w n m g :=
  ⟨latch h r.tag x.names,latch h r.socket x.sockets,
    latch h (fun _ => r.force) x.force,latch h (fun _ => r.permit) x.permit,
    latch (Bool.xor h true) (fun _ => ((socketLayout n).parse r.socket).required) x.outside⟩

def freeze (x : Columns w n m g) : Packed w m :=
  ⟨x.names,List.ofFn (fun i => x.outside i 0) ++
    frames (socketLayout n) (fun i => (socketLayout n).parse (x.sockets i)),
    fun i => x.force i 0,fun i => x.permit i 0⟩

/-- Reference contents only. The loop starts with empty columns. -/
def saved (m g : ℕ) (xs : List (Bool × PairData w n)) : Columns w n m g :=
  ⟨(column m PairData.tag xs).value,(column m PairData.socket xs).value,
    (column m (fun r : PairData w n => fun _ : Fin 1 => r.force) xs).value,
    (column m (fun r : PairData w n => fun _ : Fin 1 => r.permit) xs).value,
    (column g (fun r : PairData w n => fun _ : Fin 1 => ((socketLayout n).parse r.socket).required)
      (complement xs).value).value⟩

theorem saved_cons (m g : ℕ) (h : Bool) (r : PairData w n) (rs : List (Bool × PairData w n)) :
    saved m g ((h,r)::rs) = insertRow h r (saved m g rs) := by
  simp only [saved,column,complement,List.map_cons,compact,insertRow,latch]

theorem freeze_saved (m g : ℕ) (rs : List (Bool × PairData w n)) :
    freeze (saved m g rs) = (partitionRows m g rs).value := rfl

theorem switch_price (w n m g : ℕ) :
    partitionCost w n m g = 1+3*area w n m g := rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.ReverseBank
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.ReverseBank.saved_cons
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.ReverseBank.freeze_saved
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.ReverseBank.switch_price
