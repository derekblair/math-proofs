import URMDecisionRound

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
open Routing
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)

/-- The variable-width rank request has its own head. In the
other direction the request is already the working index. -/
inductive Path where
  | down
  | up (target : Head)

structure Station where
  path : Path
  ctx : Context
  marker : List Bool
  force : List Bool
  permit : List Bool
  index : List Bool
  bill : Bill
  work : ℕ

def decideWord (x y : List Bool) : Path → (Path × Bool × List Bool) × ℕ
  | .down =>
    let z := subtractIndex x y
    ((.down,z.1.2,z.1.1),z.2)
  | .up h =>
    let a := Spindle.popZero h
    let u := Shuttle.word (.credit a.bit) y x false
    ((.up a.head,a.bit,u.bits),a.work+u.work)

theorem decide_up {d : ℕ} (bit : Bool) (xs f : List Bool) (x y : Bus d) :
    decideWord (List.ofFn x) (List.ofFn y) (.up ⟨bit::xs,f⟩) =
      ((.up ⟨xs,bit::f⟩,bit,creditIndex bit (List.ofFn y) (List.ofFn x)),20*d+5) := by
  exact congrArg (fun a : (Bool × List Bool × List Bool) × ℕ =>
    ((Path.up ⟨a.1.2.1,bit::f⟩,a.1.1,a.1.2.2),a.2)) (addIndex_eq bit xs y x)

/-- A round consumes one mark. Only the selected direction runs.
The exclusion probe precedes the two mask switches in either case. -/
def round (v : Station) : Station :=
  let u := prepare v.ctx v.marker v.force v.permit
  let y := decideWord v.index u.1.1.reply.count v.path
  let z := commit u.1.1.pending y.1.2.1
  ⟨y.1.1,u.1.1.reply.next,u.1.1.markerTape,z.1.1,z.1.2,y.1.2.2,
    v.bill.add u.1.2,v.work+3+u.2+y.2+z.2⟩

abbrev Result := (Walk × Bill) × ℕ

def stop (v : Station) : Result :=
  match v.path with
  | .down => finish v.ctx v.marker v.permit v.index v.force v.bill v.work
  | .up _ => finish v.ctx v.marker v.permit v.force v.index v.bill v.work

def driveBits : List Bool → List Bool → Station → Result
  | [], _, v => stop v
  | b::bs, f, v => driveBits bs (b::f) (round v)

def drive (h : Head) (v : Station) := driveBits h.live h.free v

theorem drive_step (h : Head) (v : Station) :
    drive h v =
      match getBit h with
      | none => stop v
      | some (_,k) => drive k (round v) := by
  obtain ⟨xs,f⟩ := h
  cases xs <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.decide_up
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.drive_step
