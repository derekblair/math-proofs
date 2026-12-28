import URMSerialResidues
import URMHeadPort

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
open Routing
variable {n m : ℕ}

/-- Three ordered tapes per operand. The flag tape has one bit. -/
structure Strips where
  flag : List Bool
  key : List Bool
  coeff : List Bool

def splitCell (x : Cell n m) : Strips :=
  ⟨[x.live],List.ofFn x.data.objective,List.ofFn x.data.residue⟩

theorem cell_record (x : Cell n m) :
    let a := splitCell x
    a.flag ++ (a.key ++ a.coeff) = record (cellLayout n m) x := by
  change [x.live] ++ (List.ofFn x.data.objective ++ List.ofFn x.data.residue) =
    List.ofFn (concatenate (flagBit.write x.live)
      (concatenate x.data.objective x.data.residue))
  rw [Assembly.list_concat,Assembly.list_concat]
  have h : List.ofFn (flagBit.write x.live) = [x.live] := by
    rw [List.ofFn_succ,List.ofFn_zero] <;> rfl
  rw [h]

structure Core where
  prod : Strips
  best : Strips
  gates : ℕ
  extra : ℕ

/-- Read the two flags and push both new ones. All other lengths
are determined by end tests. The counters only record work. -/
def operate (x y : Strips) : Core :=
  let l := x.flag.headD false
  let r := y.flag.headD false
  let s := scores l r x.key y.key
  let z := residues l r s.left s.right x.coeff y.coeff
  ⟨⟨[l && r],s.prod,z.prod⟩,⟨[l || r],s.best,z.best⟩,
    s.gates+z.gates+2,s.extra+z.extra+8⟩

def coreFee (n m : ℕ) := scoresFee (n+1)+residuesFee (width m)+8

theorem operate_eq (x y : Cell n m) :
    operate (splitCell x) (splitCell y) =
      ⟨splitCell (product x y).value,splitCell (compete x y).value,
        (product x y).gates+(compete x y).gates,coreFee n m⟩ := by
  rw [product_gates,compete_gates]
  have h : 31*(n+1)+(11*width m*width m+13*width m)+2 = priceP n m+priceA n m := by
    unfold priceP priceA
    omega
  have first (b : Bool) : [b].headD false = b := rfl
  simp only [operate,splitCell,first,scores_eq,residues_eq,h,coreFee,
    product,productValue,compete,bestValue,mux,bypassBits]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.cell_record
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.operate_eq
