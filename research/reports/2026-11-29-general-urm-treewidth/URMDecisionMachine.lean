import URMDecisionInput

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
open Routing
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)

open Forest.Stream

def Station.total (v : Station) := v.bill.total+v.work

def install (js q d : List Bool) (z : Boot) (e : Bill) : Request → Head × Station
  | .unrank i =>
    let h := start js
    (⟨h.1.1,[]⟩,⟨.down,z.next,h.1.2,q,d,i,e,1+h.2⟩)
  | .rank xs =>
    let u := zeros js
    let h := start u.1.1
    (⟨h.1.1,[]⟩,⟨.up ⟨xs,[]⟩,z.next,h.1.2,q,d,u.1.2,e,1+u.2+h.2⟩)

def sealAnswer (out : List Bool) (fee : ℕ) (z : Result) : Account :=
  ⟨⟨⟨out,some z.1.1.bits,z.1.1.paid⟩,fee⟩,z.1.2,z.2⟩

def collect (fee : ℕ) (z : (Answer × Bill) × ℕ) : Account :=
  ⟨⟨z.1.1,fee⟩,z.1.2,z.2⟩

theorem install_eq (js q d : List Bool) (z : Boot) (a : Request) (e : Bill) (fee : ℕ) :
    let h := install js q d z e a
    collect fee (answer js q d z a e) = sealAnswer z.answer fee (drive h.1 h.2) := by
  cases a <;> rfl

/-- These are boundaries between subroutines. The producer still
has an external cost account. No tape is supplied between calls. -/
inductive Machine (m : ℕ) where
  | build (t B N q : ℕ) (xs bs : List Bool) (k : Bus (m+1)) (a : Request)
  | send (bs : List Bool) (s : Dense.Streams m) (k : Bus (m+1)) (a : Request)
  | check (bs t input force permit k : List Bool) (a : Request) (fee : ℕ)
  | walk (out : List Bool) (fee : ℕ) (h : Head) (v : Station)
  | halt (z : Account)

variable {m : ℕ}

/-- The first component observes work. The second carries every
value needed to choose and execute the next transition. -/
def step : Machine m → Option (ℕ × Machine m)
  | .build t B N q xs bs k a =>
    let s := (Handoff.readInput t B N q m xs).1.previous.result.program.value
    some (0,.send bs s k a)
  | .send bs s k a =>
    let b := Delivery.sendTape bs
    let t := Delivery.sendTape s.tape
    let i := Delivery.sendTape s.input
    let q := sendWord s.force
    let d := sendWord s.permit
    let u := sendWord k
    let fee := b.2+t.2+i.2+q.2+d.2+u.2
    some (fee,.check b.1 t.1 i.1 q.1 d.1 u.1 a fee)
  | .check bs t input force permit k a fee =>
    let u := walkScreen bs input force
    if u.check.bad then
      let p := u.work+rejectWork u.info.exponent.length u.info.edges.length
      some (p,.halt ⟨⟨⟨disabled u.info,none,p⟩,fee⟩,⟨p,0⟩,0⟩)
    else
      let z := walkBoot u.info t u.check.bank k (u.work+markerWork u.info.edges.length)
      let h := install u.info.decisions u.force permit z.1 z.2 a
      some (h.2.total,.walk z.1.answer fee h.1 h.2)
  | .walk out fee h v =>
    match getBit h with
    | none =>
      let z := sealAnswer out fee (stop v)
      some (z.total-v.total,.halt z)
    | some (_,k) =>
      let w := round v
      some (w.total-v.total,.walk out fee k w)
  | .halt _ => none

inductive Trace : Machine m → ℕ → ℕ → Account → Prop where
  | done (z : Account) : Trace (.halt z) 0 0 z
  | tick {x y : Machine m} {p j q : ℕ} {z : Account}
      (go : step x = some (p,y)) (rest : Trace y j q z) : Trace x (j+1) (p+q) z

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.install_eq
