import URMEmitTree
import URMDecisionUniform

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision

open URMTreewidth Forest Forest.Stream Linker Linker.Allocation.Growth
variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

/-- One compatibility pass per pair in the tree decoded from
the actual input. Charged in addition to the full original tally. -/
def compatibilityWork (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :=
  let xs := Allocation.namedInput B td a Q D
  let u := Forest.decoded t td.nodeCount (Nat.log 2 (Fintype.card V)) xs
  total (CodeGen.Emit.localWork td.introEdges.card) u

theorem framed_gates (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) :
    (Forest.prepare t B td a Q D).gates ≤ (framedPrepare t B td a Q D).gates := by
  simp only [Forest.prepare,framedPrepare,framedRead_eq _ _ _ _ _ _ (prepare_nodes valid B a Q D),
    wordRead_eq]
  exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

theorem compatibility_le (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (selector : Bus (td.introEdges.card+1))
    (v : Question td.introEdges.card) :
    compatibilityWork t B td a Q D ≤ 34 * earlier t B td a Q D selector v := by
  have h := (CodeGen.Emit.named_bound valid B a Q D).1
  have old : (framedPrepare t B td a Q D).gates ≤ Pulse.preparation t B td a Q D := by
    unfold Pulse.preparation
    omega
  have prev : Pulse.preparation t B td a Q D ≤ earlier t B td a Q D selector v := by
    unfold earlier
    omega
  exact h.trans (Nat.mul_le_mul_left _ ((framed_gates valid B a Q D).trans (old.trans prev)))

theorem include_join {k t R j cost rest : ℕ} {z : Account}
    (two : 2 ≤ R) (prev : z.charge rest + j ≤ ceiling k t R)
    (paid : cost ≤ 34*rest) :
    z.charge rest + j + cost ≤ ceiling (k+10) t R := by
  have first := Spool.amplify k t R two
  have second := Spool.amplify (k+5) t R two
  change z.charge rest + j + cost ≤ ceiling (k+5+5) t R
  unfold Account.charge at prev ⊢
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.framed_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.compatibility_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.include_join
