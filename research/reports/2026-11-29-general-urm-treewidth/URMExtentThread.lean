import URMExtentWalk
import URMExtentNamed

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent
open Dense Routing URMTreewidth Forest.Stream
open Memory.Frame (marks)
variable {m : ℕ}

/-- Split the unary edge count only on guard success. One copy
seeds recovery. The other controls the chosen decision loop.
Each iteration passes the returned tapes to its successor. -/
def threaded (n g : ℕ) (ns ms t input : List Bool) (force permit : Bus m)
    (k : Bus (m+1)) : Pulse.Session n m :=
  let h := HeadTape.screen g input false
  if h.1 then
    let y : Cell n m := ⟨false,loadValue n (0,0)⟩
    let w := emit [] (record (cellLayout n m) y)
    ⟨⟨⟨y,g⟩,w.1,t,g,w.2⟩,none⟩
  else
    let u := Memory.Frame.spread ms ⟨[],[],0⟩
    let a := recover ns u.first t
    let c := play n m a.steps a.code h.2
    let y := c.out
    let z := y.result
    let s : Supply := ⟨c.clock,y.code,y.bank,u.cost+a.cost+c.cost⟩
    let w := z.out.value.data.objective
    let v : Maps m :=
      ⟨fun i => start z (runDown w k u.second s force permit i).1.result,
       fun M => start z (runUp w k u.second s force permit M).1.result⟩
    ⟨⟨⟨z.out.value,g+z.out.gates⟩,z.bits,z.rest,g+z.reads,z.writes⟩,some v⟩

theorem threaded_eq (n g : ℕ) (x : Streams m) (k : Bus (m+1))
    (len : x.tape.length = tapeBits n m x.steps) :
    threaded n g (marks n) (marks m) x.tape x.input x.force x.permit k =
      Serial.session n g x k := by
  simp only [threaded,spread_zero,recover_eq x.tape len,play_eq,runDown_eq,runUp_eq,
    fixedTest,Serial.session]

theorem named_threaded {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V}
    {G : SimpleGraph V} (valid : td.RootValid G t) (B : ℕ)
    (a : Input V) (Q D : Finset (Sym2 V)) (k : Bus (td.introEdges.card+1)) :
    let m := td.introEdges.card
    let n := Nat.log 2 m + 1 + B
    let p := (Handoff.named t B td a Q D).1.previous.result
    let x := p.program.value
    threaded n p.guard (marks n) (marks m) x.tape x.input x.force x.permit k =
      Serial.session n p.guard x k := by
  intro m n p x
  exact threaded_eq n p.guard x k (named_length valid B a Q D)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent.threaded_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent.named_threaded
