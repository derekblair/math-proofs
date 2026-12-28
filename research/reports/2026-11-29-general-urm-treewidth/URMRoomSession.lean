import URMRoomWalk
import URMSieveSession

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (Pack linked size cells)

open Routing Decision URMTreewidth Forest.Stream Linker
open Memory.Frame (marks)
variable {m : ℕ}

theorem screened (g : ℕ) (xs : List Bool) (a : Bool) :
    (HeadTape.screen g xs a).2.length = xs.length-g := by
  induction g generalizing xs a with
  | zero => rfl
  | succ g ih =>
    rw [HeadTape.screen,ih,List.length_tail]
    omega

theorem check (B g : ℕ) (s : Dense.Streams m) (k : Bus (m+1)) (a : Request)
    (fee : ℕ) (input : s.input.length = g+bankSize (Nat.log 2 m+1+B) m)
    (code : s.tape.length = tapeBits (Nat.log 2 m+1+B) m s.steps) :
    throughout (Nat.log 2 m+1+B) s.steps (Decision.Machine.check (m:=m) (marks B) s.tape
      s.input (List.ofFn s.force) (List.ofFn s.permit) (List.ofFn k) a fee) := by
  let n := Nat.log 2 m+1+B
  let b := (HeadTape.screen g s.input false).2
  let p := setup B n m g+markerWork m
  have screen := screenBits_eq B g s.input s.force input
  cases bad : (HeadTape.screen g s.input false).1 with
  | true =>
    rw [throughout]
    simp only [Decision.step,localCall,walkScreen_eq,screen,bad,if_true,halt,and_self]
  | false =>
    have bc : b.length = bankSize n m := by
      unfold b n
      rw [screened,input]
      omega
    have before := (walkBoot_spec s.tape b k p code).1
    have result := boot_eq s.tape b k p code
    dsimp only [n,b,p] at before result
    rw [throughout]
    simp only [Decision.step,localCall,walkScreen_eq,screen,bad,Bool.false_eq_true,if_false,
      masks,decisions_eq,before,result]
    exact ⟨initial_ok code bc,installed _ _ _ _ _ _ _ _ _ _ _ code⟩

theorem send (B g : ℕ) (s : Dense.Streams m) (k : Bus (m+1)) (a : Request)
    (input : s.input.length = g+bankSize (Nat.log 2 m+1+B) m)
    (code : s.tape.length = tapeBits (Nat.log 2 m+1+B) m s.steps) :
    throughout (Nat.log 2 m+1+B) s.steps (Decision.Machine.send (marks B) s k a) := by
  rw [throughout]
  simp only [Decision.step,localCall,Delivery.sendTape_eq,sendWord_eq,true_and]
  exact check B g s k a _ input code

/-- The same limit holds for the unconditioned solve and every
exclusion solve along either walk. On rejection there is no solve. -/
theorem named {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V}
    {G : SimpleGraph V} (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (k : Bus (td.introEdges.card+1)) (v : Request) :
    let m := td.introEdges.card
    let p := (Handoff.named t B td a Q D).1.previous.result
    throughout (Nat.log 2 m+1+B) p.program.value.steps (Decision.Machine.build t B td.nodeCount
      (Fintype.card V) (Allocation.namedInput B td a Q D) (marks B) k v) := by
  intro m p
  rw [throughout]
  simp only [Decision.step,localCall,true_and]
  exact send B p.guard p.program.value k v (input_size valid B a Q D)
    (Extent.named_length valid B a Q D)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.screened
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.check
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.send
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.named
