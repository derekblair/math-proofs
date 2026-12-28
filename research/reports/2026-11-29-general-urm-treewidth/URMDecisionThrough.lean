import URMDecisionDirect

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
open Forest.Stream URMTreewidth Linker
open Memory.Frame (marks)

/-- Generate the program once. Its streams enter the six transfers
and its counters are added to the meter returned by the interpreter.
The initial unit of the transition count replaces the build step. -/
def through (t B N q m : ℕ) (x : Spool.Direct.InputTape t) (bs : List Bool)
    (k : Bus (m+1)) (a : Request) : Machine m × ℕ × ℕ :=
  let z := Spool.Direct.production t B N q m x
  let s := z.1.1.previous.result.program.value
  let r := Sieve.run (.send bs s k a) 1 0
  (r.1,r.2.1,r.2.2+(linkedFees z.1+z.2))

theorem first_send (t B N q m : ℕ) (xs bs : List Bool) (k : Bus (m+1)) (a : Request) :
    let s := (Handoff.readInput t B N q m xs).1.previous.result.program.value
    Sieve.run (Machine.build t B N q xs bs k a) 0 0 =
      Sieve.run (.send bs s k a) 1 0 := by
  intro s
  rw [Sieve.run] <;> rfl

/-- This substitution does not need a valid outline, a promised
answer or a length bound on the decoded program. -/
theorem through_eq (t B N q m : ℕ) (xs f bs : List Bool) (k : Bus (m+1)) (a : Request) :
    let z := Spool.Direct.production t B N q m (Spool.Direct.prefixed t xs f)
    let r := Sieve.run (Machine.build t B N q xs bs k a) 0 0
    through t B N q m (Spool.Direct.prefixed t xs f) bs k a =
      (r.1,r.2.1,r.2.2+(linkedFees z.1+z.2)) := by
  simp only [through,Spool.Direct.production_eq,first_send]

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

theorem through_named (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (k : Bus (td.introEdges.card+1))
    (v : Question td.introEdges.card) (j limit : ℕ) :
    let m := td.introEdges.card
    let xs := Allocation.namedInput B td a Q D
    let n := Nat.log 2 m+1+B
    let p := (Handoff.named t B td a Q D).1.previous.result
    let y := receive t B td.nodeCount (Fintype.card V) m xs (marks B) k (request v)
    let x := Machine.build t B td.nodeCount (Fintype.card V) xs (marks B) k (request v)
    Sieve.run x 0 0 = (.halt y,j,y.receipt.transfer+y.total+
      Sieve.session n p.guard p.program.value) →
    y.charge (earlier t B td a Q D k v)+j+compatibilityWork t B td a Q D+
      directCharge t B td a Q D ≤ limit → ∀ f,
      let r := through t B td.nodeCount (Fintype.card V) m
        (Spool.Direct.prefixed t xs f) (marks B) k (request v)
      r.1 = .halt y ∧ r.2.1 = j ∧ r.2.2+j ≤ limit := by
  intro m xs n p y x halt room f r
  have bill := (direct_meter valid B a Q D k v f).2
  unfold x at halt
  unfold r
  rw [through_eq]
  simp only [halt]
  refine ⟨rfl,rfl,?_⟩
  unfold Account.charge at room
  dsimp only [n,p,xs,m]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.first_send
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.through_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.through_named
