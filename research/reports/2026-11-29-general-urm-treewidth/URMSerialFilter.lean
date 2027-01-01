import URMSerialCount
import URMSerialPorts

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
open Routing
variable {n m d : ℕ}

def clip (a : Bool) (xs : List Bool) : HeadTape.Mixed :=
  let z := fork (fun _ x => a && x) xs
  ⟨z.made,xs.length,dropWord z.kept z.extra⟩

theorem clip_eq (a : Bool) (x : Bus d) :
    clip a (List.ofFn x) =
      ⟨List.ofFn (mask d a x).value,d,forkFee d+3*d+1⟩ := by
  have h : image (fun _ b => a && b) (List.ofFn x) =
      List.ofFn (mask d a x).value := by
    induction d with
    | zero => simp [image]
    | succ d ih =>
      simp only [List.ofFn_succ,image,ih,mask]
  simp only [clip,fork_eq,h,dropWord_eq,List.length_ofFn]

def filterCore (w k : List Bool) (x : Strips) : HeadTape.Mixed :=
  let a := duplicate x.key
  let b := duplicate w
  let l := compareWord a.made b.made
  let r := compareWord b.kept a.kept
  let u := tally k x.coeff
  let z := clip (x.flag.headD false && (l.1.value && r.1.value)) u.bits
  ⟨z.bits,l.1.gates+r.1.gates+2+u.gates+z.gates,
    2+a.extra+b.extra+l.2+r.2+u.extra+z.extra⟩

def filterFee (s d : ℕ) :=
  2+2*forkFee s+2*compareFee s+tallyFee d+(forkFee d+3*d+1)

theorem filterCore_eq (w : Bus (n+1)) (k : Bus (m+1)) (x : Cell n m) :
    filterCore (List.ofFn w) (List.ofFn k) (splitCell x) =
      ⟨List.ofFn (scalar w k x).value,(scalar w k x).gates,filterFee (n+1) (m+1)⟩ := by
  have h := tally_eq k x.data.residue []
  rw [List.append_nil] at h
  have first (b : Bool) : [b].headD false = b := rfl
  rw [scalar_gates]
  simp only [filterCore,splitCell,duplicate_eq,List.length_ofFn,compare_eq,h,first,clip_eq,
    wins_gates,scalar,scalarPrice,filterFee]
  congr 1 <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.clip_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.filterCore_eq
