import URMSieveEvents

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve
open Forest.Stream.Returns (Head putBit getBit)

/-- Return the opening solve with all its charges, including
the sum from the single deck traversal. -/
def launch (u : Sizes) (t b k : List Bool) (p : ℕ) : (Boot × Bill) × ℕ :=
  let x := Extent.recover u.exponent u.recoverEdges t
  let both := play ⟨u.cell,u.edges,u.socket,x.steps⟩ x.code b
  let v := both.1
  let y := v.1
  let z := Spindle.targetHeads ⟨y.next.socket,[]⟩ ⟨y.bits,[]⟩
  let s : Supply := ⟨renewSocket y.next z.timer.live,u.bank,y.code,y.bank,p+allowance y⟩
  ((⟨z.answer.live,⟨z.key.live,k,s⟩⟩,⟨p+v.2.storage,v.2.ports+z.work⟩),both.2)

theorem launch_eq (u : Sizes) (t b k : List Bool) (p : ℕ) :
    launch u t b k p = (walkBoot u t b k p,openingWork u t b) := by
  simp only [launch,play_eq,walkBoot,openingWork]

/-- Project the decision update and its arithmetic work from
the same probe, regardless of the outcome of the decision. -/
def advanceBoth (v : Station) : Station × ℕ :=
  let h := detail v.ctx v.marker v.force v.permit
  let u := h.1
  let y := decideWord v.index u.1.1.reply.count v.path
  let z := Decision.commit u.1.1.pending y.1.2.1
  (⟨y.1.1,u.1.1.reply.next,u.1.1.markerTape,z.1.1,z.1.2,y.1.2.2,
    v.bill.add u.1.2,v.work+3+u.2+y.2+z.2⟩,h.2)

theorem advanceBoth_eq (v : Station) :
    advanceBoth v = (round v,roundWork v) := rfl

variable {m : ℕ}

def tick (x : Machine m) : Option (ℕ × Machine m) :=
  match x with
  | .check bs t input force permit k a fee =>
    let u := walkScreen bs input force
    if u.check.bad then
      let p := u.work+rejectWork u.info.exponent.length u.info.edges.length
      some (p,.halt ⟨⟨⟨disabled u.info,none,p⟩,fee⟩,⟨p,0⟩,0⟩)
    else
      let z := launch u.info t u.check.bank k (u.work+markerWork u.info.edges.length)
      let h := install u.info.decisions u.force permit z.1.1 z.1.2 a
      some (h.2.total+z.2,.walk z.1.1.answer fee h.1 h.2)
  | .walk out fee h v =>
    match getBit h with
    | none =>
      let z := sealAnswer out fee (stop v)
      some (z.total-v.total,.halt z)
    | some (_,k) =>
      let w := advanceBoth v
      some (w.1.total-v.total+w.2,.walk out fee k w.1)
  | _ => step x

theorem tick_eq (x : Machine m) :
    tick x = (step x).map (fun z => (z.1+sumWork (localEvents x),z.2)) := by
  cases x with
  | build | send | halt => rfl
  | check bs t input force permit k a fee =>
    cases bad : (walkScreen bs input force).check.bad <;>
      simp only [tick,step,localEvents,bad,if_true,Bool.false_eq_true,if_false,launch_eq,
        Option.map_some,sumWork,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        Event.price,add_zero] <;> rfl
  | walk out fee h v =>
    obtain ⟨xs,f⟩ := h
    cases xs <;> simp only [tick,step,localEvents,getBit,advanceBoth_eq,
      Option.map_some,sumWork,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Event.price,add_zero] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.launch_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.advanceBoth_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.tick_eq
