import URMFrameCapture

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame
open Forest Forest.TableTape KeyBits

/-- Only the unary slots and the input tape enter the controller.
In particular the field layout, tag values, depth, row size and
address list are absent from the argument list. -/
def gather (bs xs : List Bool) : Buffer :=
  let z := capacityTapes bs
  let a := (header false xs [] [] z.cost).1
  let y := header true a.rest a.rev [] a.cost
  let s := masks z.first ⟨z.second,[],y.1.cost⟩
  let t := edges y.2 s
  capture t.second y.1.rest y.1.rev (discard t.first t.cost)

def scanPrice (b u v k : ℕ) :=
  let d := depth b
  initPrice b+5*(u+1)+7*v+5+b*(7*d+8)+1+v*(3*(7*d+1)+5)+1+3*d+1+7*k+1

variable {b u v : ℕ}

theorem gather_eq (hu : u ≤ 3*b) (hv : v ≤ 3*b)
    (xs tail : List Bool) (len : xs.length = rowWidth b u v) :
    gather (marks b) (tag u (tag v xs) ++ tail) =
      ⟨(tag u (tag v xs)).reverse,tail,scanPrice b u v xs.length⟩ := by
  have head := next_header v 0 xs tail (tag u []).reverse (initPrice b+5*(u+1))
  rw [zero_add] at head
  change header true (tag v xs ++ tail) (tag u []).reverse [] (initPrice b+5*(u+1)) = _ at head
  have mask (p : ℕ) :
      masks (marks b) ⟨marks (depth b),[],p⟩ =
        ⟨marks (depth b),marks (b*(2+depth b)),p+b*(7*depth b+8)+1⟩ := by
    have h := masks_eq b (depth b) 0 p
    rw [zero_add] at h
    exact h
  have width : b*(2+depth b)+v*(1+3*depth b) = xs.length :=
    ((rowWidth_affine hu hv).symm.trans len.symm)
  simp only [gather,capacity_eq,first_header,List.append_nil,head,mask,edges_eq,
    width,discard_eq,capture_eq,scanPrice]
  rw [rev_tag u (tag v xs),rev_tag v xs,List.append_assoc]

structure Read where
  key : List Bool
  copy : List Bool
  rest : List Bool
  cost : ℕ

def read (bs xs : List Bool) : Read :=
  let z := gather bs xs
  let r := HeadTape.restore z.rev [] z.cost
  let a := transfer r.1
  ⟨a.first,a.second,z.rest,r.2+a.cost⟩

def charge (b u v k : ℕ) :=
  let n := u+1+(v+1+k)
  scanPrice b u v k+5*n+1+toll n

theorem read_eq (hu : u ≤ 3*b) (hv : v ≤ 3*b)
    (xs tail : List Bool) (len : xs.length = rowWidth b u v) :
    let w := tag u (tag v xs)
    read (marks b) (w ++ tail) = ⟨w,w,tail,charge b u v xs.length⟩ := by
  simp only [read,gather_eq hu hv xs tail len,HeadTape.restore_eq,List.reverse_reverse,
    List.append_nil,List.length_reverse,transfer_eq,tag_length,charge]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.gather_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.read_eq
