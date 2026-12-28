import URMSerialWords

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
open HeadTape
variable {d n : ℕ}

/-- Both bypasses run, even if neither argument is present. -/
def bypasses (l r : Bool) (x y best : List Bool) : Mixed :=
  let u := choose l best y
  let v := choose r u.bits x
  ⟨v.bits,u.gates+v.gates,u.extra+v.extra⟩

def bypassBits (l r : Bool) (x y best : Bus d) :=
  (selectBus d r (selectBus d l best y).value x).value

theorem bypasses_eq (l r : Bool) (x y z : Bus d) :
    bypasses l r (List.ofFn x) (List.ofFn y) (List.ofFn z) =
      ⟨List.ofFn (bypassBits l r x y z),6*d,2*passFee d⟩ := by
  simp only [bypasses,choose_eq,bypassBits]
  congr 1 <;> omega

structure Scores where
  prod : List Bool
  best : List Bool
  left : Bool
  right : Bool
  gates : ℕ
  extra : ℕ

/-- Four forks per input provide the five uses of its score. The
last pair of copies supplies both bypasses after the top selection. -/
def scores (l r : Bool) (x y : List Bool) : Scores :=
  let a := duplicate x
  let b := duplicate y
  let p := scored a.made b.made
  let c := duplicate a.kept
  let d := duplicate b.kept
  let u := compareWord c.made d.made
  let e := duplicate c.kept
  let f := duplicate d.kept
  let v := compareWord f.made e.made
  let g := duplicate e.kept
  let h := duplicate f.kept
  let top := choose u.1.value g.made h.made
  let z := bypasses l r g.kept h.kept top.bits
  ⟨p.bits,z.bits,u.1.value,v.1.value,p.gates+u.1.gates+v.1.gates+top.gates+z.gates,
    a.extra+b.extra+p.extra+c.extra+d.extra+u.2+e.extra+f.extra+v.2+
    g.extra+h.extra+top.extra+z.extra⟩

def scoresFee (s : ℕ) := 8*forkFee s+scoreFee s+2*compareFee s+3*passFee s

theorem scores_eq (l r : Bool) (x y : Bus (n+1)) :
    let a := (wins n x y).value
    let b := (wins n y x).value
    scores l r (List.ofFn x) (List.ofFn y) =
      ⟨List.ofFn (scoreSum n x y).value,
       List.ofFn (bypassBits l r x y (selectBus (n+1) a x y).value),
       a,b,31*(n+1),scoresFee (n+1)⟩ := by
  simp only [scores,duplicate_eq,List.length_ofFn,scored_eq,compare_eq,wins_gates,
    choose_eq,bypasses_eq,scoresFee]
  congr 1 <;> omega

theorem scores_closed (s : ℕ) : scoresFee s = 252*s+43 := by
  unfold scoresFee scoreFee compareFee passFee forkFee
  ring

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.bypasses_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.scores_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.scores_closed
