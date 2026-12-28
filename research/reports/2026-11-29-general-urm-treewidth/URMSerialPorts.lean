import URMSerialCells

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
open Routing
variable {n m : ℕ}

/-- At the boundary charge a write and move per input bit, then
a read and move per output bit. Both outputs are delivered. -/
def supply (x : Cell n m) : Strips × ℕ :=
  let u := emit [] (List.ofFn x.data.objective)
  let v := emit [] (List.ofFn x.data.residue)
  (⟨[x.live],u.1,v.1⟩,2*(1+(u.2+v.2)))

theorem supply_eq (x : Cell n m) :
    supply x = (splitCell x,2*cellBits n m) := by
  simp only [supply,emit_spec,List.append_nil,List.length_ofFn,splitCell,cellBits]

def deliver (n m : ℕ) (x : Strips) : Cell n m × ℕ :=
  let u := pull (n+1) x.key
  let v := pull (width m) x.coeff
  (⟨x.flag.headD false,⟨u.value,v.value⟩⟩,2*(1+(u.reads+v.reads)))

theorem deliver_eq (x : Cell n m) :
    deliver n m (splitCell x) = (x,2*cellBits n m) := by
  have bits {d : ℕ} (z : Bus d) : pull d (List.ofFn z) = ⟨z,[],d⟩ := by
    simpa only [List.append_nil] using pull_spec d z []
  have first (b : Bool) : [b].headD false = b := rfl
  simp only [deliver,splitCell,first,bits,cellBits] <;> rfl

structure Both (n m : ℕ) where
  prod : Cell n m
  best : Cell n m
  gates : ℕ
  extra : ℕ

def arithmetic (x y : Cell n m) : Both n m :=
  let a := supply x
  let b := supply y
  let z := operate a.1 b.1
  let p := deliver n m z.prod
  let q := deliver n m z.best
  ⟨p.1,q.1,z.gates,a.2+b.2+z.extra+p.2+q.2⟩

def fee (n m : ℕ) := coreFee n m + 8*cellBits n m

theorem arithmetic_eq (x y : Cell n m) :
    arithmetic x y = ⟨(product x y).value,(compete x y).value,
      (product x y).gates+(compete x y).gates,fee n m⟩ := by
  simp only [arithmetic,supply_eq,operate_eq,deliver_eq,fee]
  congr 1 <;> omega

theorem fee_closed (n m : ℕ) :
    fee n m = 60*width m*width m+155*width m+260*(n+1)+83 := by
  rw [fee,coreFee,scores_closed,residues_closed,cellBits]
  omega

theorem fee_le (n m : ℕ) : fee n m ≤ 13*(priceP n m+priceA n m) := by
  simp only [fee_closed,priceP,priceA,mul_assoc]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.supply_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.deliver_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.arithmetic_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.fee_closed
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.fee_le
