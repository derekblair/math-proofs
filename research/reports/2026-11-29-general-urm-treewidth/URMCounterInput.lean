import URMCounterTree
import URMForestFramePrepare
import URMStreamTagReserve

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.CounterTape
open URMTreewidth KeyBits KeyBits.Canon Linker Linker.Producer
variable {b k : ℕ}

def fieldExtra (p : Payload b) :=
  extraCost (depth b)*(p.privateCount+p.edgeCount) +
    extraCost (probeWidth b)*(p.edgeCount+rowWidth b p.privateCount p.edgeCount+1)

theorem description_extra (n m : ℕ) (o : Outline b k) :
    Tags.scriptCharge fieldExtra (description n m o) = total (rawExtra m) (openTree o) := by
  apply Tags.description_charge
  intro t
  rw [← raw_payloads,List.map_map] <;> rfl

theorem tag_extra (n m : ℕ) (o : Outline b k) :
    total (fun c => extraCost (depth b)*(3*Tags.count (rawStates m c))) (openTree o) =
      extraCost (depth b)*(3*Tags.scriptCharge tagChecks (description n m o)) := by
  rw [Tags.description_tests]
  have scale (f : Tree b → ℕ) (a : ℕ) (t : Tree b) :
      total (fun c => a*f c) t = a*total f t := by
    induction t <;> simp_all only [total,mul_add]
  simp only [← mul_assoc]
  exact scale (fun c => Tags.count (rawStates m c)) (extraCost (depth b)*3) (openTree o)

def inputCost (t N q m : ℕ) (xs : List Bool) :=
  let tree := decoded t N (Nat.log 2 q) xs
  total (readerExtra m) tree + total (rawExtra m) tree

theorem input_le (t B N q m : ℕ) (xs : List Bool) (ok : enoughNodes t B N q m xs) :
    inputCost t N q m xs ≤ 8*(framedRead t B N q m xs).gates := by
  have h := tree_le m (decoded t N (Nat.log 2 q) xs)
  simp only [inputCost,framedRead_eq t B N q m xs ok,wordRead_eq]
  omega

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

def surcharge (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :=
  inputCost t td.nodeCount (Fintype.card V) td.introEdges.card (Allocation.namedInput B td a Q D)

theorem surcharge_le (valid : td.RootValid G t) (B : ℕ) (a : Input V) (Q D : Finset (Sym2 V)) :
    surcharge t B td a Q D ≤ 8*(framedPrepare t B td a Q D).gates :=
  input_le _ _ _ _ _ _ (prepare_nodes valid B a Q D)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.CounterTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.CounterTape.description_extra
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.CounterTape.tag_extra
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.CounterTape.input_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.CounterTape.surcharge_le
