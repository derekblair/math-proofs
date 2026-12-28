import URMDecisionCapacity

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
open Routing
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)

namespace SerialPair

def closePair (v : Out) : Out :=
  let z := Spindle.turn v.temp v.left
  ⟨z.dst,v.right,z.src,v.carry,v.work+z.work⟩

def result (o : Mode) : State → Out
  | .read v =>
    let a := feed o v.left v.right v.temp v.carry
    closePair {a with work := v.work+a.work}
  | .deliver v => closePair v
  | .done v => v

theorem tick_result (o : Mode) (s : State) : result o (tick o s) = result o s := by
  cases s with
  | done => rfl
  | read x =>
    obtain ⟨⟨l,f⟩,r,t,c,w⟩ := x
    cases l with
    | nil => rfl
    | cons b l =>
      simp only [tick,getBit,result]
      rw [feed_step o ⟨b::l,f⟩]
      simp only [getBit,add_assoc]
  | deliver x =>
    obtain ⟨l,r,⟨t,f⟩,c,w⟩ := x
    cases t with
    | nil => rfl
    | cons b t =>
      simp only [tick,getBit,result,closePair]
      rw [Spindle.turn_step ⟨b::t,f⟩]
      simp only [getBit,add_assoc]

theorem replay (o : Mode) (j : ℕ) (s : State) :
    result o (after o j s) = result o s := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih => exact (ih _).trans (tick_result o s)

theorem finished (o : Mode) (s : State) :
    after o (steps s) s = .done (result o s) := by
  have a := after_steps o (steps s) s
  have b := replay o (steps s) s
  rw [Nat.sub_self] at a
  rw [← b]
  cases h : after o (steps s) s with
  | done => rfl
  | read | deliver => rw [h] at a; simp only [steps] at a; omega

theorem pair_path (o : Mode) (l r : Head) (k : List Bool) (c : Bool) :
    after o (2*l.live.length+2) (initial l r k c) = .done (pairHeads o l r k c) := by
  have h := finished o (initial l r k c)
  simpa only [initial,steps,List.length_nil,add_zero,result,closePair,zero_add,pairHeads] using h

end SerialPair

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.SerialPair.tick_result
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.SerialPair.replay
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.SerialPair.finished
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.SerialPair.pair_path
