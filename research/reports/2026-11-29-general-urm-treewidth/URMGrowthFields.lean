import URMGrowthRules

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth
open KeyBits Routing

theorem slotsPoly : PolyCost Dims.b :=
  basic (by intro p; unfold Dims.size Dims.b; omega)

theorem nodesPoly : PolyCost Dims.N :=
  basic (by intro p; unfold Dims.size; omega)

theorem verticesPoly : PolyCost Dims.q :=
  basic (by intro p; unfold Dims.size; omega)

theorem edgesPoly : PolyCost Dims.m :=
  basic (by intro p; unfold Dims.size; omega)

theorem wordPoly : PolyCost Dims.v := verticesPoly.log.add (fixed 1)

theorem weightPoly : PolyCost Dims.n := by
  have h : PolyCost Dims.B := basic (by intro p; unfold Dims.size; omega)
  exact (edgesPoly.log.add (fixed 1)).add h

theorem pairPoly : PolyCost Dims.w := wordPoly.add wordPoly

theorem residuePoly : PolyCost (fun p => width p.m) :=
  (edgesPoly.add (fixed 1)).times (edgesPoly.add (fixed 1))

theorem cellPoly : PolyCost (fun p => cellBits p.n p.m) :=
  (fixed 1).add ((weightPoly.add (fixed 1)).add residuePoly)

theorem keyPoly : PolyCost (fun p => keyWidth p.b) := by
  have bits := (((fixed 7).times slotsPoly).add (fixed 1)).log.add (fixed 1)
  exact (((fixed 11).times slotsPoly).add (fixed 2)).add (((fixed 10).times slotsPoly).times bits)

theorem attemptPoly : PolyCost Dims.A := by
  have u := (slotsPoly.add (fixed 1)).log
  have rows := (u.add (fixed 3)).times (((fixed 15).times slotsPoly).add (fixed 2))
  have branches := ((u.add (fixed 4)).times (((fixed 7).times slotsPoly).add (fixed 1))).add (fixed 1)
  exact rows.add (rows.add branches)

theorem addressPoly : PolyCost (fun p => Selector.addrWidth p.N p.b) :=
  (((nodesPoly.times (fixed 3)).log).add (fixed 1)).add attemptPoly

/-- The enumeration factors in canonicalization were already isolated
in the attempt bound. Account for the remaining field operations. -/
theorem canonicalPoly : PolyCost (fun p => Canon.factor p.b + KeyBits.gateLimit p.b) := by
  have k := (fixed 3).times slotsPoly
  have u := slotsPoly.add k
  have w : PolyCost (fun p => fieldWidth p.b (3*p.b) (3*p.b)) :=
    ((((fixed 7).times slotsPoly).add (fixed 1)).maximum
      ((u.add k).add (fixed 1))).log.add (fixed 1)
  have read := (k.times (u.times (((fixed 4).times w).add (fixed 2)))).add
    (u.times (u.times (((fixed 6).times w).add (fixed 2))))
  have tests := ((fixed 2).times
    (((((fixed 2).times slotsPoly).add (k.times u)).add k).add (u.times u))).add (fixed 9)
  have flags := slotsPoly.times (fixed 1)
  have row : PolyCost (fun p => rowWidth p.b (3*p.b) (3*p.b)) := by
    simp only [rowWidth,spanBits_eq]
    exact flags.add (flags.add ((k.times (w.add w)).add ((k.times (fixed 1)).add (u.times w))))
  have search := read.add ((read.add (tests.add (fixed 1))).add ((fixed 3).times row))
  exact search.add (((fixed 2).times keyPoly).add (fixed 1))

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth.slotsPoly
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth.nodesPoly
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth.verticesPoly
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth.edgesPoly
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth.wordPoly
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth.weightPoly
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth.pairPoly
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth.residuePoly
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth.cellPoly
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth.keyPoly
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth.attemptPoly
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth.addressPoly
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth.canonicalPoly
