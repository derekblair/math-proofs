import URMGrowthFields

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth
open Sequential Assembly Routing Dense

theorem arithmeticPoly : PolyCost (fun p => priceP p.n p.m + priceA p.n p.m + 1) := by
  have s := weightPoly.add (fixed 1)
  have prod := (((fixed 10).times s).add (((fixed 11).times residuePoly).times residuePoly)).add (fixed 1)
  have best := (((fixed 21).times s).add ((fixed 13).times residuePoly)).add (fixed 1)
  exact (prod.add best).add (fixed 1)

theorem scalarPoly : PolyCost (fun p => scalarPrice p.n p.m) := by
  have k := edgesPoly.add (fixed 1)
  have s := ((fixed 12).times (weightPoly.add (fixed 1))).add (fixed 2)
  exact (s.add (((fixed 6).times k).times k)).add k

theorem subtotalPoly (extra : ℕ) :
    PolyCost (fun p => subtotal p.n p.m (p.N*3) p.m extra) := by
  simp only [subtotal_eq]
  have k := edgesPoly.add (fixed 1)
  have mux := (fixed 3).times cellPoly
  have c := cellPoly.add edgesPoly
  have a := arithmeticPoly.add (mux.times (((fixed 3).times edgesPoly).add (fixed 2)))
  have linear := ((fixed 2).add ((fixed 2).times c)).add (k.times a)
  have step := ((((fixed 2).times edgesPoly).add scalarPoly).add
    ((fixed 6).times edgesPoly)).add ((fixed extra).times k)
  have base := (c.add ((k.times mux).times edgesPoly)).add (edgesPoly.times step)
  have r := nodesPoly.times (fixed 3)
  have quad := ((fixed 1).add (k.times mux)).times (r.times r)
  exact (quad.add (linear.times r)).add base

theorem transfersPoly :
    PolyCost (fun p => transfers p.n p.m (p.N*3) p.m) := by
  simp only [transfers_eq]
  have bank := edgesPoly.times ((fixed 2).add (weightPoly.add (fixed 1)))
  have k := edgesPoly.add (fixed 1)
  have c := (fixed 2).add ((fixed 2).times (cellPoly.add edgesPoly))
  have linear := k.times ((c.add ((fixed 3).times bank)).add cellPoly)
  have single := (((fixed 2).times cellPoly).add edgesPoly).add bank
  have base := (k.times single).add (((fixed 2).times edgesPoly).times bank)
  have r := nodesPoly.times (fixed 3)
  have quad := (k.times ((fixed 1).add cellPoly)).times (r.times r)
  exact (quad.add (linear.times r)).add base

theorem selectorPoly :
    PolyCost (fun p => Selector.cost p.w (Selector.addrWidth p.N p.b) p.m (p.N*3)) := by
  have r := nodesPoly.times (fixed 3)
  have operands := (((fixed 2).times r).add (fixed 1)).times edgesPoly
  exact (operands.times (((fixed 2).times pairPoly).add (fixed 2))).add
    ((r.times r).times (((fixed 2).times addressPoly).add (fixed 2)))

theorem layoutPoly : PolyCost (fun p =>
    layoutCost p.w p.n p.m (p.q*p.q) (p.q*p.q) p.N + 2*(p.q*p.q)) := by
  have pairs := verticesPoly.times verticesPoly
  have row := (pairPoly.add ((fixed 2).add (weightPoly.add (fixed 1)))).add (fixed 2)
  have part := (fixed 1).add ((fixed 3).times ((edgesPoly.times row).add pairs))
  have test := nodesPoly.times (((fixed 2).times pairPoly).add (fixed 2))
  exact (pairs.times (test.add part)).add ((fixed 2).times pairs)

theorem allowanceBound (extra : ℕ) :
    MeasuredCost (fun p => Dense.allowance p.w p.n p.m (p.q*p.q) p.N p.b extra) := by
  have walk := (subtotalPoly extra).add transfersPoly
  have keys := (nodesPoly.add (fixed 1)).times canonicalPoly
  exact layoutPoly.lift.add (selectorPoly.add (keys.add walk)).twice

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth.arithmeticPoly
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth.scalarPoly
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth.subtotalPoly
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth.transfersPoly
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth.selectorPoly
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth.layoutPoly
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth.allowanceBound
