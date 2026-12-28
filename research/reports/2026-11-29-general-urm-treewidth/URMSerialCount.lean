import URMSerialField
import URMSerialConstants

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
open Routing
variable {m : ℕ}

def consume : List Bool → CountTape → CountTape
  | [], u => u
  | a::ks, u => consume ks (countStep a u)

theorem consume_last (ks : List Bool) (a : Bool) (u : CountTape) :
    consume (ks ++ [a]) u = countStep a (consume ks u) := by
  induction ks generalizing u with
  | nil => rfl
  | cons b bs ih => exact ih (countStep b u)

theorem consume_eq (k : Bus (m+1)) (x : Bus (width m)) (j : ℕ)
    (h : j ≤ m+1) (t : List Bool) (p : ℕ) :
    consume (region (paddedBits k) 0 j)
      ⟨region (paddedBits x) 0 ((m+1)*j) ++ t,List.ofFn (zero (m+1)),0,p⟩ =
      ⟨t,List.ofFn (accumulate (m+1) (paddedBits k) (fields m x) j).value,
        6*(m+1)*j,p+j*(3+passFee (m+1))⟩ := by
  revert h t
  induction j with
  | zero =>
    intro h t
    simp [region,consume,accumulate]
  | succ j ih =>
    intro h t
    rw [region_flag,region_field m x j h,List.append_assoc,consume_last,
      ih (by omega),countStep_eq,accumulate]
    congr 1 <;> ring

def tally (k xs : List Bool) : CountTape :=
  let z := fork (fun _ _ => false) k
  let v := consume z.kept ⟨xs,z.made,0,z.extra⟩
  ⟨v.tail,v.bits,v.gates,v.extra+1⟩

def tallyFee (d : ℕ) := forkFee d + d*(3+passFee d)+1

theorem tally_eq (k : Bus (m+1)) (x : Bus (width m)) (t : List Bool) :
    tally (List.ofFn k) (List.ofFn x ++ t) =
      ⟨t,List.ofFn (accumulate (m+1) (paddedBits k) (fields m x) (m+1)).value,
        6*(m+1)*(m+1),tallyFee (m+1)⟩ := by
  have h := consume_eq k x (m+1) le_rfl t (forkFee (m+1))
  rw [region_full,region_full] at h
  simp only [tally,zero_fork,h,tallyFee]

theorem tally_closed (d : ℕ) : tallyFee d = 12*d*d+23*d+4 := by
  unfold tallyFee forkFee passFee
  ring

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.consume_last
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.consume_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.tally_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.tally_closed
