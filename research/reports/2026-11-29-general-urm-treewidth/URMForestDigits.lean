import URMForestDirect
import URMRadixSolve

/-!
The packed forest evaluator and the polynomial solver give the same
optional objective and all the same integer coefficients, even when
the intermediate residue is zero at a reachable row.
-/
set_option autoImplicit false
namespace URMForestLift.Reduction.Summary.Bits.Program.Residue
open URMBitRun.Graph URMChoice URMTreewidth
variable {p w : ℕ} {es : List (URMBitRun.Graph.Row p w)}

def digits (m : ℕ) (z : Value (Ring m)) : ℤ × (ℕ → ℤ) :=
  (z.1,fun i => (z.2.val / (2^(m+1))^i % 2^(m+1) : ℕ))

theorem lift {V : Type} [inst : DecidableEq V] [Fintype V] (ord : LinearOrder V)
    {G : SimpleGraph V} {td : NiceTD V} {t m : ℕ} {a : Input V}
    (valid : td.RootValid G t) (req : (↑a.required : Set (Sym2 V)) ⊆ G.edgeSet)
    (edges : td.introEdges.card = m) :
    (solve (seed m) (instructions a t td)).map (digits m) =
    (solve (Polynomial.X : Poly) (instructions a t td)).map (fun z => (z.1,fun i => z.2.coeff i)) := by
  subst m
  let := ord
  cases Subsingleton.elim inst ord.toDecidableEq
  change (Radix.packed a t td).map (digits td.introEdges.card) = _
  cases eq : solve (Polynomial.X : Poly) (instructions a t td) with
  | none => rw [Radix.packed_eq,eq]; rfl
  | some v =>
    let z := changeValue (Radix.specialize td.introEdges.card) v
    have packed : Radix.packed a t td = some z := by rw [Radix.packed_eq,eq]; rfl
    have digits_eq := ((Radix.histogram valid req).2 z packed).2.2
    have coeff := ((solve_histogram valid req).2 v eq).2.2
    rw [packed]
    change some (digits td.introEdges.card z) = some (v.1,fun i => v.2.coeff i)
    refine congrArg some (Prod.ext rfl (funext fun i => ?_))
    exact (congrArg Nat.cast (digits_eq i)).trans (coeff i).symm

theorem required (h : Simple.Promise es) :
    (↑(PacketGraph.input es).required : Set (Sym2 (BitVec p))) ⊆ (PacketGraph.graph es).edgeSet := by
  rw [← (PacketGraph.root h).2.2]
  exact Finset.coe_subset.mpr (PacketGraph.required h)

theorem recover (h : Simple.Promise es) :
    (value es).map (digits es.length) =
    (solve (Polynomial.X : Poly) (instructions (PacketGraph.input es)
      (width es) (PacketGraph.td (tree es)))).map (fun z => (z.1,fun i => z.2.coeff i)) :=
  lift (LinearOrder.lift' BitVec.toNat BitVec.toNat_injective) (PacketGraph.root h)
    (required h) (PacketGraph.edges h)

end URMForestLift.Reduction.Summary.Bits.Program.Residue
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Residue.digits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Residue.lift
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Residue.required
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Residue.recover
