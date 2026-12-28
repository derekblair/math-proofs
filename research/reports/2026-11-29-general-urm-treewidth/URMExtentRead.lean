import URMExtentExact

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent
open Routing Memory.Frame

structure Result where
  code : List Bool
  steps : List Bool
  pending : List Bool
  cost : ℕ

def recover (ns ms xs : List Bool) : Result :=
  let a := initial ns ms
  let z := scan xs a.first a.second [] [] a.cost
  let w := HeadTape.restore z.saved [] (discard z.pin z.cost)
  ⟨w.1,z.count,z.left,w.2⟩

def cost (n m r : ℕ) :=
  let d := first n m
  let t := tapeBits n m r
  startCost n m+8*t+extra d r+1+3*(d+r)+1+5*t+1

theorem recover_eq {n m r : ℕ} (xs : List Bool) (len : xs.length = tapeBits n m r) :
    recover (marks n) (marks m) xs = ⟨xs,marks r,[],cost n m r⟩ := by
  have h := scan_eq r (first n m) (first n m) 0 xs [] (startCost n m)
    (len.trans (size_eq n m r))
  change scan xs (marks (first n m)) (marks (first n m)) [] [] (startCost n m) = _ at h
  simp only [recover,initial_eq,h,zero_add,List.append_nil,discard_eq,
    HeadTape.restore_eq,List.reverse_reverse,List.length_reverse,len,cost]

theorem cost_le (n m r : ℕ) : cost n m r ≤ 39*tapeBits n m r+3 := by
  have a := start_le n m
  have b := extra_le (first n m) r
  have c := fits (first n m) r
  have e := size_eq n m r
  simp only [cost]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent.recover_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent.cost_le
