import URMWireEdge

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Wire
open KeyBits Routing
open Sequential (frames_length)
open Sequential.Serial (duplicate_eq forkFee zipPass zipPass_eq passFee dropWord dropWord_eq)
open Sequential.Serial.Memory.Frame (marks)
open Sequential.Serial.Ribbon.Raw.Storage (portCopy portCopy_eq)

variable {b n m : ℕ}

structure ForgetResult where
  kept : List Bool
  rest : List Bool
  allowed : Bool
  active : List Bool
  covered : List Bool
  work : ℕ

def clearBit (a hit : Bool) := a && Bool.xor hit true

/-- The old payload is retained for the pre-projection ranks.
Clear both masks on separate passes from one generated selector.
Drain the unused masks, index and remaining body. -/
def forget (b : ℕ) (xs tags : List Bool) : ForgetResult :=
  let a := stage b xs
  let u := tap a.a a.c tags [] [] 0
  let z := portCopy u.mask
  let l := zipPass clearBit 2 a.spare z.kept
  let r := zipPass clearBit 2 a.next z.made
  let p := a.work+u.work+z.extra+l.extra+l.gates+r.extra+r.gates+2
  let q := dropWord a.c' (dropWord a.a' p)
  let w := dropWord a.body (dropWord u.index q)
  ⟨a.kept,u.rest,Bool.xor u.active true || u.covered,l.bits,r.bits,w⟩

def forgetFee (b n m x : ℕ) :=
  let w := fieldWidth b n m
  setup b n m+(19*b+3)+forkFee b+2*passFee b+4*b+2+
    2*(3*b+1)+(3*x+1)+(3*(gap m w+(b+m)*w)+1)

theorem forget_eq (s : Row b n m) (x : Fin b) (rest : List Bool) :
    forget b (payload s) (tag x.val rest) =
      ⟨payload s,rest,(dropGuard s x).value,List.ofFn (Forget.clear x s.1),
        List.ofFn (Forget.clear x s.2.1),forgetFee b n m x.val⟩ := by
  have clear (a : Bus b) : (fun i => clearBit (a i) (hot x i)) = Forget.clear x a := by
    funext i
    by_cases h : i = x <;> simp [clearBit,hot,Forget.clear,h]
  simp only [forget,stage_eq,tap_eq,List.reverse_nil,List.nil_append,List.append_nil,
    List.length_nil,portCopy_eq,duplicate_eq,List.length_ofFn,zipPass_eq,dropWord_eq,
    clear,dropGuard,marks,List.length_replicate,List.length_append,columns_length,ranks,
    frames_length,forgetFee]
  congr 1 <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Wire
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Wire.forget_eq
