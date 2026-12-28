import URMDecisionJoin
import URMRosterRoute

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
open URMTreewidth Forest Forest.Stream Linker Linker.Allocation.Growth

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

/-- Count the packed route (including its own compatibility pass)
and dimension generation, full payload loads and serial tests for each group. Keep the
older compatibility work as a separate summand in the solver. -/
def admissionWork (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :=
  let xs := Allocation.namedInput B td a Q D
  let u := Forest.decoded t td.nodeCount (Nat.log 2 (Fintype.card V)) xs
  total (CodeGen.Emit.Feed.localWork td.introEdges.card) u +
    total (CodeGen.Roster.localWork td.introEdges.card) u

/-- Child scan payments plus marker writes and actual setup on
the deposited keys. The tests are still costed on aligned ports. -/
def scheduledWork (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :=
  let xs := Allocation.namedInput B td a Q D
  let u := Forest.decoded t td.nodeCount (Nat.log 2 (Fintype.card V)) xs
  total (CodeGen.Roster.scheduled ⟨KeyBits.tag t [],[]⟩ td.introEdges.card) u

theorem scheduled_le (t B : ℕ) (td : NiceTD V) (a : Input V)
    (Q D : Finset (Sym2 V)) (selector : Bus (td.introEdges.card+1))
    (v : Question td.introEdges.card) :
    scheduledWork t B td a Q D ≤ earlier t B td a Q D selector v + admissionWork t B td a Q D := by
  have h : scheduledWork t B td a Q D ≤ Memory.Frame.price t B td a Q D +
      admissionWork t B td a Q D := by
    let s : Forest.Stream.Returns.Head := ⟨KeyBits.tag t [],[]⟩
    have z : s.live.length = t+1 := by simp only [s,KeyBits.tag_length,List.length_nil,add_zero]
    exact CodeGen.Roster.total_route s z td.introEdges.card
      (Forest.decoded t td.nodeCount (Nat.log 2 (Fintype.card V)) (Allocation.namedInput B td a Q D))
  unfold earlier
  omega

theorem admission_le (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (selector : Bus (td.introEdges.card+1))
    (v : Question td.introEdges.card) :
    admissionWork t B td a Q D ≤ 394 * earlier t B td a Q D selector v := by
  let xs := Allocation.namedInput B td a Q D
  let u := Forest.decoded t td.nodeCount (Nat.log 2 (Fintype.card V)) xs
  let m := td.introEdges.card
  let p := earlier t B td a Q D selector v
  have route : total (CodeGen.Emit.Feed.localWork m) u ≤ 5*(34*p) :=
    (CodeGen.Emit.Feed.named_bound valid B a Q D).trans
      (Nat.mul_le_mul_left 5 (compatibility_le valid B a Q D selector v))
  have old : (framedPrepare t B td a Q D).gates ≤ Pulse.preparation t B td a Q D := by
    unfold Pulse.preparation
    omega
  have prev : Pulse.preparation t B td a Q D ≤ p := by
    unfold p earlier
    omega
  have scan : total (CodeGen.Roster.localWork m) u ≤ 224*(Forest.prepare t B td a Q D).gates :=
    CodeGen.Roster.decoded_bound t B td.nodeCount (Fintype.card V) m xs
  have paid := scan.trans (Nat.mul_le_mul_left 224 ((framed_gates valid B a Q D).trans (old.trans prev)))
  change total (CodeGen.Emit.Feed.localWork m) u + total (CodeGen.Roster.localWork m) u ≤ 394*p
  omega

theorem include_admission {k t R j compat tests rest : ℕ} {z : Account}
    (two : 2 ≤ R) (prev : z.charge rest + j ≤ ceiling k t R)
    (first : compat ≤ 34*rest) (second : tests ≤ 394*rest) :
    z.charge rest + j + compat + tests ≤ ceiling (k+10) t R := by
  have one := Spool.amplify k t R two
  have nextBound := Spool.amplify (k+5) t R two
  change z.charge rest + j + compat + tests ≤ ceiling (k+5+5) t R
  unfold Account.charge at prev ⊢
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.admission_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.include_admission
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.scheduled_le
