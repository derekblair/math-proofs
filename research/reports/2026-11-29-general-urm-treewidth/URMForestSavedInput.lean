import URMForestFramePrepare
import URMGrowthUniform

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open URMTreewidth Linker Linker.Producer Linker.Allocation.Growth
open Stream.Returns (saveLimit)

/-- The other projection of the very same observation used by the
linker. This records reads, writes, scratch moves and tests for the
waiting operands only. No second execution is required. -/
def savedAt (t B N q m : ℕ) (xs : List Bool) :=
  let k := Nat.log 2 q
  let n := Nat.log 2 m + 1 + B
  let o := (readOutline t k N (slotInput t N q xs).1).value
  let s := (Stream.wordProduce n m o).val.value.value.script []
  let buf := emptyBuffer ((k+1)+(k+1)) (Selector.addrWidth N (t+1)) n m
  (Stream.Returns.measured (t+1) N s.1 buf).2

theorem savedAt_bound (t B N q m : ℕ) (xs : List Bool) (le : enoughNodes t B N q m xs) :
    let k := Nat.log 2 q
    let n := Nat.log 2 m + 1 + B
    let D := total (fun _ => 1) (decoded t N k xs)
    savedAt t B N q m xs ≤ saveLimit ((k+1)+(k+1)) (Selector.addrWidth N (t+1)) n m *
      (D * 2^attemptBits (t+1)) := by
  let k := Nat.log 2 q
  let n := Nat.log 2 m + 1 + B
  let o := (readOutline t k N (slotInput t N q xs).1).value
  let buf := emptyBuffer ((k+1)+(k+1)) (Selector.addrWidth N (t+1)) n m
  have h := Stream.Returns.measured_eq (description n m o)
    (Stream.Frames.description_fits n m o) N le [] buf
  dsimp only [buf,o,n,k] at h
  simp only [savedAt,Stream.wordProduce_eq,Stream.write_eq,h]
  exact Stream.Returns.waiting_limit n m o buf

def savedFactor (p : Dims) :=
  saveLimit p.w (Selector.addrWidth p.N p.b) p.n p.m

theorem savedFactor_poly : PolyCost savedFactor := by
  have word := cellPoly.add (((fixed 1).add pairPoly).add ((fixed 1).add addressPoly))
  exact (fixed 16).add ((fixed 2).times word)

variable {V : Type} [LinearOrder V] [Fintype V]

def savedPrepare (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :=
  savedAt t B td.nodeCount (Fintype.card V) td.introEdges.card (Allocation.namedInput B td a Q D)

theorem savedPrepare_bound {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}
    (valid : td.RootValid G t) (B : ℕ) (a : Input V) (Q D : Finset (Sym2 V)) :
    savedPrepare t B td a Q D ≤
      savedFactor (dims t B td) * (td.nodeCount * 2^attemptBits (t+1)) := by
  have h := savedAt_bound _ _ _ _ _ _ (prepare_nodes valid B a Q D)
  simp only [decoded_nodes valid B a Q D] at h
  exact h

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.savedAt_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.savedFactor_poly
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.savedPrepare_bound
