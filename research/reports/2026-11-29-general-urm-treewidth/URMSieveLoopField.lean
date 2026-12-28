import URMSieveLoop

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.Loop
open Forest.Stream.Returns (Head putBit getBit)

def span (s : SerialPair.State) :=
  (SerialPair.data s).left.live.length+(SerialPair.data s).temp.live.length

theorem span_tick (o : Mode) (s : SerialPair.State) :
    span (SerialPair.tick o s) = span s := by
  cases s with
  | done => rfl
  | read v =>
    obtain ⟨⟨l,f⟩,r,t,c,p⟩ := v
    cases l <;> simp only [span,SerialPair.tick,SerialPair.data,getBit,putBit,List.length_cons] <;>
      omega
  | deliver v =>
    obtain ⟨l,r,⟨t,f⟩,c,p⟩ := v
    cases t <;> simp only [span,SerialPair.tick,SerialPair.data,getBit,putBit,List.length_cons] <;>
      omega

theorem span_after (o : Mode) (s : SerialPair.State) (j : ℕ) :
    span (SerialPair.after o j s) = span s := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih => rw [SerialPair.after,ih,span_tick]

theorem idle (o : Mode) (u : Reader) :
    let v := pairHeads o u.acc u.tape u.spare false
    v.temp.live = [] ∧ v.left.live.length = u.acc.live.length := by
  let z := feed o u.acc u.tape ⟨[],u.spare⟩ false
  have h : (pairHeads o u.acc u.tape u.spare false).temp.live = [] :=
    (Spindle.turn_eq z.temp z.left).1
  have a := span_after o (SerialPair.initial u.acc u.tape u.spare false)
    (2*u.acc.live.length+2)
  rw [SerialPair.pair_path] at a
  refine ⟨h,?_⟩
  simpa only [span,SerialPair.data,SerialPair.initial,h,List.length_nil,add_zero] using a

theorem field_path (h : Head) (a : Bool) (u : Reader) :
    ∃ c p, Path (.active h a (Shuttle.start u.acc u.tape u.spare false))
      (13*u.acc.live.length+2) p (wait h (nextField a u) a c) ∧
      (nextField a u).work = u.work+3+p ∧
      (nextField a u).acc.live.length = u.acc.live.length := by
  let o := Mode.joint true a
  let v := pairHeads o u.acc u.tape u.spare false
  obtain ⟨empty,len⟩ := idle o u
  have tr := lift_pair h (Shuttle.pair_path (.joint true a) u.acc u.tape u.spare false)
  have temp : v.temp = ⟨[],v.temp.free⟩ :=
    congrArg (fun xs => Head.mk xs v.temp.free) empty
  refine ⟨v.carry,v.work,?_,?_,?_⟩
  · have eq : Shuttle.finish v = ⟨.done v.carry,v.left,v.right,⟨[],v.temp.free⟩⟩ :=
      congrArg (fun t => Shuttle.Frame.mk (.done v.carry) v.left v.right t) temp
    change Path _ (13*u.acc.live.length+2) v.work (.active h a (Shuttle.finish v)) at tr
    rw [eq] at tr
    rw [nextField,Shuttle.pass_eq]
    exact tr
  · rw [nextField,Shuttle.pass_eq] <;> rfl
  · rw [nextField,Shuttle.pass_eq]
    exact len

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.Loop
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.Loop.span_tick
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.Loop.span_after
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.Loop.idle
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.Loop.field_path
