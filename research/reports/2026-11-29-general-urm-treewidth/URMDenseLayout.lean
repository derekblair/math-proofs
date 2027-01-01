import URMDenseBank

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense
open Sequential KeyBits URMTreewidth
variable {w n : ℕ}

/-- Binary inputs only. The number of edge and nonedge slots is
fixed by the shape supplied to the circuit. -/
def arrange (m g : ℕ) (es : List (Bus w)) (xs : List (PairData w n)) : Output (Packed w m) :=
  let z := markRows es PairData.tag xs
  let y := partitionRows m g z.value
  ⟨y.value,z.gates+y.gates⟩

def layoutCost (w n m g H L : ℕ) :=
  H * (L*(2*w+2) + partitionCost w n m g)

theorem arrange_gates (m g : ℕ) (es : List (Bus w)) (xs : List (PairData w n)) :
    (arrange m g es xs).gates = layoutCost w n m g xs.length es.length := by
  simp only [arrange,markRows_gates,partitionRows_gates,markRows_value,List.length_map,
    layoutCost,mul_add]

variable {V : Type} [LinearOrder V] [Fintype V]

def inputRows (p : BitField (Sym2 V) w) (n : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) :=
  (ordered (allPairs V)).map (pairData p n a Q D)

theorem arrange_spec (p : BitField (Sym2 V) w) (n : ℕ) (td : NiceTD V)
    (a : Input V) (Q D : Finset (Sym2 V)) :
    let E := td.introEdges
    let g := (outside E).card
    arrange E.card g ((occurrences td).map p.bits) (inputRows p n a Q D) =
      ⟨referenceBank p n E a Q D,
        layoutCost w n E.card g (allPairs V).card (occurrences td).length⟩ := by
  intro E g
  let es := (occurrences td).map p.bits
  let xs := inputRows p n a Q D
  have hit : (markRows es PairData.tag xs).value = marked E (pairData p n a Q D) :=
    markRows_spec td p PairData.tag (pairData p n a Q D) (fun _ => rfl) (ordered (allPairs V))
  have val : (arrange E.card g es xs).value = referenceBank p n E a Q D := by
    simp only [arrange,hit]
    exact partitionRows_value p n E a Q D
  have size := arrange_gates E.card g es xs
  have lx : xs.length = (allPairs V).card := by
    unfold xs inputRows
    rw [List.length_map,ordered_length]
  have le : es.length = (occurrences td).length := List.length_map
  rw [lx,le] at size
  change arrange E.card g es xs = _
  rw [← val,← size]

/-- Count even duplicate introductions. The number of possible pairs
and hence the number of missing positions are at most |V| squared. -/
theorem layout_bound (w n : ℕ) (td : NiceTD V) :
    let N := Fintype.card V * Fintype.card V
    let m := td.introEdges.card
    layoutCost w n m (outside td.introEdges).card (allPairs V).card (occurrences td).length ≤
      layoutCost w n m N N td.nodeCount := by
  intro N m
  have h : (allPairs V).card ≤ N := allPairs_size V
  have g : (outside td.introEdges).card ≤ N := outside_size _
  have l := occurrences_length td
  unfold layoutCost partitionCost
  gcongr

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense.arrange_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense.arrange_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense.layout_bound
