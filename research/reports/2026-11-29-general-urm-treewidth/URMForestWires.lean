import URMForestDigits
import URMRadixScoreFields

/-!
Specialize the counted wire evaluator to the separator compiler with
no hypotheses on signed weights beyond the packet layout. Its objective
bus uses a bias. Its residue fields read the same digits as the reply.
-/
set_option autoImplicit false
namespace URMForestLift.Reduction.Summary.Bits.Program.Residue
open URMBitRun.Graph URMChoice PacketGraph
open Radix.Circuit (wireTable wireLookup readValue valueGates number fieldBits)
variable {p w : ℕ} {es : List (URMBitRun.Graph.Row p w)}

theorem amounts (es : List (URMBitRun.Graph.Row p w)) (e : Sym2 (BitVec p)) :
    ((input es).weight e).natAbs ≤ 2^w := by
  induction e using Sym2.ind with
  | _ x y =>
    change (((Simple.lookup es x.toNat y.toNat).map fun a : URMBitRun.Graph.Row p w => a.2.2.2.toInt).getD 0).natAbs ≤ _
    cases Simple.lookup es x.toNat y.toNat with
    | none => exact Nat.zero_le _
    | some a => exact Bitmap.amount true a.2.2.2

def wires (es : List (URMBitRun.Graph.Row p w)) :=
  let n := Nat.log 2 es.length + 1 + w
  let c := compile (seed es.length) (PacketGraph.program (tree es))
  wireLookup (key (initial (width es+1))) (wireTable n c)

theorem wired (h : Simple.Promise es) :
    (wires es).map readValue = decode es.length w (output es) := by
  have cap := Storage.price_bound (input es) (root h).1 (fun _ => 0) w (fun e _ => amounts es e)
  rw [edges h] at cap
  unfold wires
  rw [(answer h).2,value]
  have eq := Radix.Circuit.wireSolve (seed es.length)
    (instructions (input es) (width es) (td (tree es))) cap
  rw [numbered h] at eq ⊢
  exact eq

theorem fields (h : Simple.Promise es) {v} (ok : wires es = some v) :
    ∃ z, decode es.length w (output es) = some z ∧
      (digits es.length z).1 = Radix.Circuit.score _ v.objective ∧
      ∀ i : Fin (es.length+1), (digits es.length z).2 i.val =
        (number (es.length+1) (fieldBits es.length v.residue i) : ℤ) := by
  rw [← wired h,ok,Option.map_some]
  exact ⟨_,rfl,rfl,fun i => congrArg Nat.cast (Radix.Circuit.fieldBits_spec _ _ i).symm⟩

/-- Charge the numbered algorithm's local work separately from the
value gates. These are operation counts on the script, with no
assumption that the padded controller performs the same visits. -/
theorem work (h : Simple.Promise es) :
    total (Radix.work (seed es.length)) (PacketGraph.program (tree es)) ≤
      (tree es).nodes * 2^Radix.workBits (width es+1) := by
  have g := Radix.scheduled (seed es.length) (input es) (width es) (td (tree es))
  rw [numbered h,nodes] at g
  exact g

theorem gates (h : Simple.Promise es) :
    let m := es.length
    let n := Nat.log 2 m + 1 + w
    let k := (m+1)*(m+1)
    total (valueGates n m) (PacketGraph.program (tree es)) ≤
      (tree es).nodes * (2^attemptBits (width es+1) * (33*k*k + 7*k + 35*(n+1))) := by
  have g := Radix.Circuit.scheduled_value_gates (input es) (width es) (td (tree es)) w
  rw [edges h,numbered h,nodes] at g
  exact g

end URMForestLift.Reduction.Summary.Bits.Program.Residue
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Residue.amounts
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Residue.wired
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Residue.fields
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Residue.work
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Residue.gates
