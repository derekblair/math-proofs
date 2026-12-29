import URMReverseBankFold

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.ReverseBank
open Dense Linker.Producer
open Forest.Stream.Returns (Head)
open Sequential.Serial.Ribbon.Spindle (turn)
open Sequential.Serial.Ribbon.Spindle.ForkStep.Turn (transfer transfer_eq)
variable {w n m g : ℕ}

theorem flip_eq (xs f : List Bool) :
    transfer ⟨xs,f⟩ (Motion.fresh []) =
      ⟨⟨[],xs.reverse ++ f⟩,Motion.fresh xs.reverse,5*xs.length+1⟩ := by
  simp only [transfer_eq,turn,Motion.fresh,pour_eq,List.append_nil,
    vacate_empty xs [] (Nat.zero_le _)]

/-- Grouped tag ports deliver forward bits. The original dense
head can carry any free side. Include a full separate charge
for the bank gates and the membership gates. -/
def build (w n m g : ℕ) (ts : List (Bus (w+1))) (data edges : Head) :
    Output (Packed (w+1) m) × ℕ :=
  let r := send (words ts) []
  let z := transfer data (Motion.fresh [])
  let a := fold w n m g (Motion.fresh r.1) z.dst edges (Motion.fresh []) (saved m g []) 0 0
  (a.bank,r.2+z.work+a.paid+a.bank.gates)

def setupCost (d n m g H : ℕ) :=
  5*(H*d)+8*(H*width n)+H+2+H*partitionCost d n m g

theorem build_eq (m g : ℕ) (xs : List (PairData (w+1) n)) (es : List (Bus (w+1))) (f : List Bool) :
    build w n m g (xs.map PairData.tag) ⟨fields xs,f⟩ (Motion.fresh (words es).reverse) =
      (arrange m g es xs,xs.length*rowCharge es+setupCost (w+1) n m g xs.length) := by
  have h : words (xs.map PairData.tag) = names xs := rfl
  obtain ⟨a,b⟩ := lengths xs
  simp only [build,send_eq,List.append_nil,flip_eq,h,fold_eq]
  rw [a,b,arrange_gates,price,readFee,rowCharge,setupCost,layoutCost]
  congr 1 <;> ring

variable {V : Type} [LinearOrder V] [Fintype V]

theorem input_columns (n : ℕ) (a : Input V) (Q D : Finset (Sym2 V)) :
    let xs := inputRows (edgeCode V) n a Q D
    xs.map PairData.tag = (pairTags (vertexLog V+1) (Fintype.card V)).value ∧
      fields xs = denseBits n a Q D ∧ xs.length = (allPairs V).card := by
  simp only [inputRows,tags_spec,List.map_map,fields,denseBits,List.flatMap_map,
    List.length_map,ordered_length]
  <;> exact ⟨rfl,rfl,rfl⟩

theorem build_named (n m g : ℕ) (a : Input V) (Q D : Finset (Sym2 V))
    (es : List (Bus ((vertexLog V+1)+(vertexLog V+1)))) (f : List Bool) :
    let d := vertexLog V+1
    let q := Fintype.card V
    let H := (allPairs V).card
    build (d+vertexLog V) n m g (pairTags d q).value ⟨denseBits n a Q D,f⟩
        (Motion.fresh (words es).reverse) =
      (arrange m g es (inputRows (edgeCode V) n a Q D),H*rowCharge es+setupCost (d+d) n m g H) := by
  obtain ⟨ts,bits,len⟩ := input_columns n a Q D
  have h := build_eq (w := vertexLog V+1+vertexLog V) m g (inputRows (edgeCode V) n a Q D) es f
  rw [ts,bits,len] at h
  exact h

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.ReverseBank
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.ReverseBank.flip_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.ReverseBank.build_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.ReverseBank.input_columns
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.ReverseBank.build_named
