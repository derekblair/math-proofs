import URMSerialScores
import URMSerialMultiply

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
variable {d : ℕ}

structure Pair where
  prod : List Bool
  best : List Bool
  gates : ℕ
  extra : ℕ

/-- Each operand supplies the product, the masked sum and one
bypass. The comparison flags stay in finite control. -/
def residues (l r a b : Bool) (x y : List Bool) : Pair :=
  let u := duplicate x
  let v := duplicate y
  let p := timesWord u.made v.made
  let g := duplicate u.kept
  let h := duplicate v.kept
  let c := masked a b g.made h.made
  let z := bypasses l r g.kept h.kept c.bits
  ⟨p.bits,z.bits,p.gates+c.gates+z.gates,
    u.extra+v.extra+p.extra+g.extra+h.extra+c.extra+z.extra⟩

def residuesFee (d : ℕ) := 4*forkFee d + timesFee d d + 3*passFee d

theorem residues_eq (l r a b : Bool) (x y : Bus d) :
    residues l r a b (List.ofFn x) (List.ofFn y) =
      ⟨List.ofFn (multiply d x d y).value,
        List.ofFn (bypassBits l r x y (combine d a b x y).value),
        11*d*d+13*d,residuesFee d⟩ := by
  simp only [residues,duplicate_eq,List.length_ofFn,times_eq,masked_eq,
    bypasses_eq,residuesFee]
  congr 1 <;> omega

theorem residues_closed (d : ℕ) : residuesFee d = 60*d*d+147*d+24 := by
  rw [residuesFee,times_closed]
  unfold passFee forkFee
  ring

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.residues_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.residues_closed
