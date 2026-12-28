import URMDecisionThrough
import URMDirectControlled

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
open URMTreewidth Forest Forest.Stream Dense Linker Linker.Allocation.Growth
open Spool.Direct (prefixed)
open Memory.Frame (marks)

/-- Both the rejection and the successful session include the
slot allocation. Use only this summand of the old invoice. -/
theorem invoice_overhead {m : ℕ} {α : Type} (x : Allocation.Run m) (n g : ℕ)
    (s : Streams m) (k : Bus (m+1)) (marker move : ℕ) (select : Maps m → Measured α) :
    x.overhead ≤ invoice x n g s k marker move select := by
  simp only [invoice,Pulse.sessionBill]
  split <;> first | omega | (unfold Allocation.cost; omega)

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

theorem allocation_le (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (k : Bus (td.introEdges.card+1)) (v : Question td.introEdges.card) :
    Allocation.overheadCost t td ≤ earlier t B td a Q D k v := by
  have h : (framedPrepare t B td a Q D).value.overhead = Allocation.overheadCost t td := by
    rw [framedPrepare_eq valid,Allocation.prepare_eq valid]
  rw [← h]
  have part {m : ℕ} {α : Type} (x : Allocation.Run m) (n g : ℕ)
      (s : Streams m) (j : Bus (m+1)) (marker move : ℕ) (select : Maps m → Measured α)
      (u w y r l : ℕ) :
      x.overhead ≤ u+((w+(y+(r+invoice x n g s j marker move select)))+l) := by
    have h₀ := invoice_overhead x n g s j marker move select
    omega
  cases v <;> simp only [earlier] <;> apply part

theorem control_le (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (k : Bus (td.introEdges.card+1)) (v : Question td.introEdges.card) :
    Spool.Direct.Control.overhead t td + 2*td.nodeCount ≤ 22*earlier t B td a Q D k v := by
  have num := tree_lower (Allocation.named td)
  rw [Allocation.named_nodes] at num
  have h := Spool.Direct.Control.overhead_le t td
  have init := allocation_le valid B a Q D k v
  unfold Allocation.overheadCost at h init
  omega

/-- Execute the callback machine instead of parsing a typed outline
before production. Keep the original handoff transition and add the
observed dispatch count to the interpreter count. -/
def controlled (t B N q m : ℕ) (x : Spool.Direct.InputTape t) (bs : List Bool)
    (k : Bus (m+1)) (a : Request) : Option (Machine m × ℕ × ℕ) :=
  match Spool.Direct.Control.execute t B N q m x with
  | none => none
  | some z =>
    let s := z.1.1.previous.result.program.value
    let r := Sieve.run (.send bs s k a) 1 0
    some (r.1,r.2.1+2*N,r.2.2+(linkedFees z.1+z.2))

theorem controlled_eq (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (k : Bus (td.introEdges.card+1)) (v : Question td.introEdges.card)
    (f : List Bool) :
    let m := td.introEdges.card
    let x := prefixed t (Allocation.namedInput B td a Q D) f
    let r := through t B td.nodeCount (Fintype.card V) m x (marks B) k (request v)
    controlled t B td.nodeCount (Fintype.card V) m x (marks B) k (request v) =
      some (r.1,r.2.1+2*td.nodeCount,r.2.2+Spool.Direct.Control.overhead t td) := by
  simp only [controlled,Spool.Direct.Control.execute_named valid B a Q D,through,add_assoc]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.invoice_overhead
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.allocation_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.control_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.controlled_eq
