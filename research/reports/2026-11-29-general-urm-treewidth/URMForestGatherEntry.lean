import URMForestReadColumns

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open URMForestLift.Reduction.Output (Entry row)
variable {b n k v m d : ℕ}

/-- The two varying dimensions come from the length wires. Casting
changes the type of the row, with no change to its data. -/
def fromLengths (i j : ℕ) (hi : i = n) (hj : j = k) (x : Row b n k) (sign : ℤ) : Entry b :=
  ⟨i,j,cast (congrArg₂ (Row b) hi.symm hj.symm) x,sign⟩

theorem fromLengths_eq (i j : ℕ) (hi : i = n) (hj : j = k) (x : Row b n k) (sign : ℤ) :
    fromLengths i j hi hj x sign = ⟨n,k,x,sign⟩ := by
  subst i
  subst j
  rfl

variable (B T : Finset (Fin v)) (t : URMForestLift.Reduction.Tree (Fin m) (Fin v))
    (cover : Fin v → Bool) (u : Fin v → ℕ) (w : Fin m → Weight)

/-- The counter array drives the full columns before compaction.
Only the specification uses the reference order embeddings. -/
def gatherEntry (hv : v < 2^d) (hm : m < 2^d) (sign : ℤ) : Output (Entry B.card) :=
  let r := rankArray (used B t.edges) (fun i => digits d (inputRanks u w i))
  let z := treeColumns B T t cover w r.value
  have sizes := treeColumns_lengths B T t cover w r.value hv hm
  let x := readColumns B t.edges (t.vertices \ B).card z.value
    (treeColumns_valid B T t cover w r.value hv hm)
  ⟨fromLengths (number (d+1) z.value.privateSize) (number (d+1) z.value.edgeSize)
    sizes.2.1 sizes.2.2 x sign,r.gates+z.gates⟩

theorem gatherEntry_eq (hv : v < 2^d) (hm : m < 2^d) (sign : ℤ)
    (hu : ∀ x, u x < 2^d) (hw : ∀ i, (ofLex (w i)).1 < 2^d) :
    gatherEntry B T t cover u w hv hm sign =
      ⟨⟨_,_,row B T t cover u w,sign⟩,rankPrice v m d + columnPrice v m d⟩ := by
  have room : v+m < 2^(d+1) := by
    rw [pow_succ]
    omega
  let r := rankArray (used B t.edges) (fun i => digits d (inputRanks u w i))
  have data : readColumns B t.edges (t.vertices \ B).card (treeColumns B T t cover w r.value).value
      (treeColumns_valid B T t cover w r.value hv hm) = row B T t cover u w := by
    rw [readColumns_eq B T t cover w r.value hv hm]
    exact congrArg Output.value (rankedRow_eq B u w T t cover hu hw room)
  dsimp only [r] at data
  simp only [gatherEntry,fromLengths_eq,data,rankArray_gates,treeColumns_gates]

/-- Failed scans use empty masks and discard the packed entry. Endpoints
can still be wired to the input because no occurrence is enabled. -/
def rejectedTree (p : Fin m → Fin v × Fin v) : URMForestLift.Reduction.Tree (Fin m) (Fin v) :=
  ⟨∅,∅,p,fun i hi => (Finset.notMem_empty i hi).elim,
    fun i hi => (Finset.notMem_empty i hi).elim⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.fromLengths_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.gatherEntry_eq
