import URMRawRequest

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)
variable {m : ℕ}

theorem runBits_eq (B g : ℕ) (x : Dense.Streams m) (k : Bus (m+1)) (a : Question m)
    (input : x.input.length = g+bankSize (Nat.log 2 m+1+B) m)
    (code : x.tape.length = tapeBits (Nat.log 2 m+1+B) m x.steps) :
    let n := Nat.log 2 m+1+B
    runBits (marks B) x.tape x.input (List.ofFn x.force) (List.ofFn x.permit)
        (List.ofFn k) (request a) =
      view (Pulse.session n g x k) a (Ribbon.price B n g x) := by
  cases h : (HeadTape.screen g x.input false).1 with
  | true =>
    simp only [runBits,screenBits_eq B g x.input x.force input,h,if_true,
      disabled_eq,exponents,masks,view,Pulse.session,Ribbon.price,Option.map]
  | false =>
    have first := boot_eq x.tape (HeadTape.screen g x.input false).2 k
      (setup B (Nat.log 2 m+1+B) m g+markerWork m) code
    simp only [runBits,screenBits_eq B g x.input x.force input,h,Bool.false_eq_true,
      if_false,masks,first,decisions_eq,view,Pulse.session,Ribbon.price,Option.map,
      HeadTape.replay_eq,HeadTape.trial_eq]
    cases a <;> simp only [reply,request,unrank_eq,rank_eq,project,start]

open URMTreewidth Forest.Stream
variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

theorem run_named (valid : td.RootValid G t) (B : ℕ)
    (a : Input V) (Q D : Finset (Sym2 V)) (k : Bus (td.introEdges.card+1))
    (v : Question td.introEdges.card) :
    let m := td.introEdges.card
    let n := Nat.log 2 m+1+B
    let p := (Handoff.named t B td a Q D).1.previous.result
    let x := p.program.value
    runBits (marks B) x.tape x.input (List.ofFn x.force) (List.ofFn x.permit)
        (List.ofFn k) (request v) =
      view (Pulse.session n p.guard x k) v (Ribbon.price B n p.guard x) := by
  intro m n p x
  exact runBits_eq B p.guard x k v (input_size valid B a Q D) (Extent.named_length valid B a Q D)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.runBits_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.run_named
