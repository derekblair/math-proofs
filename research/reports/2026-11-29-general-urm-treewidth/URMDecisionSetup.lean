import URMDecisionController
import URMDirectSetupRun

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
open URMTreewidth Forest Forest.Stream Dense Linker Linker.Allocation.Growth
open Spool.Direct (prefixed)
open Memory.Frame (marks)

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

/-- Count the same macro dispatches as controlled. The expanded
charges include both turns and the fork from the dimension word. -/
def preparedWalk (t B N q m : ℕ) (x : Spool.Direct.InputTape t) (w : Returns.Head)
    (bs : List Bool)
    (k : Bus (m+1)) (a : Request) : Option (Machine m × ℕ × ℕ) :=
  match Spool.Direct.Setup.linked t B N q m x w with
  | none => none
  | some z =>
    let s := z.1.1.previous.result.program.value
    let r := Sieve.run (.send bs s k a) 1 0
    some (r.1,r.2.1+2*N,r.2.2+(linkedFees z.1+z.2))

theorem prepared_eq (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (k : Bus (td.introEdges.card+1)) (v : Question td.introEdges.card)
    (f : List Bool) :
    let m := td.introEdges.card
    let x := prefixed t (Allocation.namedInput B td a Q D) f
    let r := through t B td.nodeCount (Fintype.card V) m x (marks B) k (request v)
    preparedWalk t B td.nodeCount (Fintype.card V) m x (Spool.Direct.Setup.word (Fintype.card V))
      (marks B) k (request v) =
      some (r.1,r.2.1+2*td.nodeCount,r.2.2+Spool.Direct.Control.overhead t td+
        Spool.Direct.Setup.extra t td.nodeCount (Fintype.card V) (Allocation.namedInput B td a Q D)) := by
  simp only [preparedWalk,Spool.Direct.Setup.linked_named valid B a Q D,through,add_assoc]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.prepared_eq
