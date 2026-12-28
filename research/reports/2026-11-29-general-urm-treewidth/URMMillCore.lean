import URMMillScores

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill
open Forest.Stream.Returns (Head putBit getBit)

variable {d n m : ℕ}

structure Fields where
  prod : List Bool
  best : List Bool
  work : ℕ

def coeffs (l r a b : Bool) (x y : List Bool) : Fields :=
  let u := portCopy x
  let v := portCopy y
  let p := multiplyBits u.made v.made
  let g := portCopy u.kept
  let h := portCopy v.kept
  let c := jointBits a b g.made h.made
  let z := passBoth l r g.kept h.kept c.1
  ⟨p.1,z.1,u.extra+v.extra+p.2+g.extra+h.extra+c.2+z.2⟩

theorem coeffs_eq (l r a b : Bool) (x y : Bus d) :
    coeffs l r a b (List.ofFn x) (List.ofFn y) =
      ⟨List.ofFn (multiply d x d y).value,
        List.ofFn (bypassBits l r x y (Circuit.combine d a b x y).value),
        33*d*d+164*d+28⟩ := by
  simp only [coeffs,portCopy_eq,duplicate_eq,multiplyBits_eq,jointBits_eq,
    passBoth_eq,List.length_ofFn,forkFee,cost_eq]
  congr 1 <;> omega

structure Result where
  prod : Strips
  best : Strips
  work : ℕ

/-- Both alternatives are always produced. Reuse the two flag
heads for the conjunction and disjunction. -/
def compute (x y : Strips) : Result :=
  let l := Spindle.popZero ⟨x.flag,[]⟩
  let r := Spindle.popZero ⟨y.flag,[]⟩
  let s := keys l.bit r.bit x.key y.key
  let z := coeffs l.bit r.bit s.left s.right x.coeff y.coeff
  let p := putBit (l.bit && r.bit) l.head
  let a := putBit (l.bit || r.bit) r.head
  ⟨⟨p.live,s.prod,z.prod⟩,⟨a.live,s.best,z.best⟩,
    l.work+r.work+s.work+z.work+6⟩

def coreCost (n m : ℕ) := 33*width m*width m+164*width m+297*(n+1)+83

theorem compute_eq (x y : Cell n m) :
    compute (splitCell x) (splitCell y) =
      ⟨splitCell (product x y).value,splitCell (compete x y).value,coreCost n m⟩ := by
  have h := congrArg (fun v : Core => Result.mk v.prod v.best (coreCost n m))
    (operate_eq x y)
  refine Eq.trans ?_ h
  have first (b : Bool) : [b].headD false = b := rfl
  simp only [compute,operate,splitCell,Spindle.popZero,getBit,putBit,first,
    keys_eq,coeffs_eq,scores_eq,residues_eq,coreCost]
  congr 1 <;> omega

theorem core_le (n m : ℕ) : coreCost n m ≤ 2*fee n m := by
  rw [coreCost,fee_closed]
  simp only [mul_assoc]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.coeffs_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.compute_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.core_le
