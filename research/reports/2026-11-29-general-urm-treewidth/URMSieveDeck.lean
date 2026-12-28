import URMMillTotal

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve
open Forest.Stream.Returns (Head putBit getBit)

/-- Both outputs and the charge come from one core invocation. -/
def selectBoth (u : List Bool) (a : Bool) (xs ys : List Bool) :
    ((List Bool × List Bool) × ℕ) × ℕ :=
  let x := Spindle.scoreHeads ⟨u,[]⟩ ⟨xs,[]⟩
  let y := Spindle.scoreHeads x.socket ⟨ys,[]⟩
  let z := Mill.compute (Spindle.strips x.output) (Spindle.strips y.output)
  let b := assemble z.best
  let p := assemble z.prod
  let v := switchCell a b.1.live p.1.live
  (((v.1,y.socket.live),x.work+y.work+b.2+p.2+v.2),z.work)

theorem selectBoth_eq (u : List Bool) (a : Bool) (xs ys : List Bool) :
    selectBoth u a xs ys = (selectArithmetic u a xs ys,Mill.atPorts u xs ys) := rfl

def issueBoth (u : List Bool) (v : Files) (w : Raw.Op) : (Value × List Bool) × ℕ :=
  let a := portCopy w.left.base
  let e := portCopy w.left.edges
  let l := portCopy u
  let r := portCopy l.kept
  let x := readPin l.made v ⟨a.kept,e.kept,w.left.regs⟩
  let y := readPin r.made x.files w.right
  let z := selectBoth r.kept w.alt x.bits y.bits
  let c := z.1
  let b := bypassPin y.files a.made e.made
  let o := switchCell w.skip b.bits c.1.1
  let p := a.extra+e.extra+(l.extra+x.ports)+(r.extra+y.ports)+c.2+b.ports+o.2
  ((⟨o.1,b.files,p⟩,c.1.2),z.2)

theorem issueBoth_eq (u : List Bool) (v : Files) (w : Raw.Op) :
    issueBoth u v w = (issue u v w,Mill.atIssue u v w) := by
  simp only [issueBoth,selectBoth_eq,issue,Mill.atIssue]

/-- Write via the two-turn controller with the hit stack as scratch. -/
def insertBits (v : Files) (xs : List Bool) : Files :=
  let q := v.regs
  let a := Spindle.ForkStep.Turn.prepend ⟨xs,[]⟩ q.stack q.field.source
  ⟨v.bank,⟨{q.field with source := a.2.1},a.1,q.work+a.2.2⟩⟩

theorem insertBits_eq (v : Files) (xs : List Bool) : insertBits v xs = Storage.commit v xs := by
  simp only [insertBits,Spindle.ForkStep.Turn.prepend_eq,Storage.commit,Storage.store]

def stepBoth (u : Deck) : Deck × ℕ :=
  let x := instruction u.clocks u.program
  let z := issueBoth u.socket u.files x.1.value
  let y := z.1
  let t := x.1.clocks
  let h := 3*(t.edges.length*u.socket.length)+2*t.past.length*t.cell.length
  let c := {t with past := (putBit true ⟨t.past,[]⟩).live}
  (⟨x.1.head,c,y.2,insertBits y.1.files y.1.bits,u.reads+x.1.reads+h,
    u.spent+x.2+5,u.ports+y.1.ports⟩,z.2)

theorem stepBoth_eq (u : Deck) : stepBoth u = (stepDeck u,Mill.atDeck u) := by
  simp only [stepBoth,insertBits_eq,issueBoth_eq,stepDeck,Mill.atDeck]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.selectBoth_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.issueBoth_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.insertBits_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.stepBoth_eq
