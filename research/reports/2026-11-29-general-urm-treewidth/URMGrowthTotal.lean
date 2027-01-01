import URMGrowthExecution

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth
open Dense Producer Template URMTreewidth

/-- Separate the numerical dimensions from the graph. Specialization
to a tree below is by definitional equality with the walk bounds. -/
def Dims.front (p : Dims) :=
  p.N*(2+2*p.v) + p.N*gateLimit p.b p.v + p.N*(p.b+p.b) +
    p.N*outlineWidth p.t (Nat.log 2 p.q)

def Dims.startup (p : Dims) :=
  let s := p.N*nodeLimit p.b (seedWidth p.w p.n p.m)
  let initial := p.N*outlineWidth p.t (Nat.log 2 p.q) + p.q*p.q*((2+(p.n+1))+2)
  initial + (p.N*perLayer p.b + p.N*(12*p.v) + p.q*(5*p.v)) + (s+s)

def Dims.limit (p : Dims) (extra : ℕ) :=
  let link := linkCost (Selector.addrWidth p.N p.b) (p.N*3) * 2^p.A
  let rest := p.N*(12*p.v) + Dense.allowance p.w p.n p.m (p.q*p.q) p.N p.b extra
  p.N*2^p.A + (p.front + (p.startup + (link + rest)))

theorem outlinePoly : PolyCost (fun p => p.N*outlineWidth p.t (Nat.log 2 p.q)) :=
  nodesPoly.times (((fixed 2).add ((fixed 2).times slotsPoly)).add ((fixed 2).times wordPoly))

theorem frontPoly : PolyCost Dims.front := by
  have rd := nodesPoly.times ((fixed 2).add ((fixed 2).times wordPoly))
  have find := slotsPoly.times (((wordPoly.times (fixed 2)).add (fixed 2)).add
    ((fixed 3).times slotsPoly))
  have update := slotsPoly.times ((fixed 3).add ((fixed 3).times wordPoly))
  have gates := nodesPoly.times ((find.add find).maximum (find.add update))
  have probes := nodesPoly.times (slotsPoly.add slotsPoly)
  exact ((rd.add gates).add probes).add outlinePoly

theorem orientationPoly : PolyCost (fun p => p.N*(12*p.v)) :=
  nodesPoly.times ((fixed 12).times wordPoly)

theorem startupBound : MeasuredCost Dims.startup := by
  have seed := (fixed 2).add (pairPoly.add ((weightPoly.add (fixed 1)).add residuePoly))
  have script := nodesPoly.times ((keyPoly.add seed).add (fixed 10)).once
  have records := (verticesPoly.times verticesPoly).times
    (((fixed 2).add (weightPoly.add (fixed 1))).add (fixed 2))
  have rd := (outlinePoly.add records).lift
  have produce := (nodesPoly.times canonicalPoly.twice).add orientationPoly.lift
  have count := (verticesPoly.times ((fixed 5).times wordPoly)).lift
  exact (rd.add (produce.add count)).add (script.add script)

theorem linkBound : MeasuredCost (fun p =>
    linkCost (Selector.addrWidth p.N p.b) (p.N*3) * 2^p.A) := by
  have unit := ((fixed 7).times addressPoly).add (fixed 1)
  have each := ((fixed 2).times unit).add ((fixed 5).times addressPoly)
  exact (((nodesPoly.times (fixed 3)).times each).add unit).once

theorem limitBound (extra : ℕ) : MeasuredCost (fun p => p.limit extra) := by
  have rest := orientationPoly.lift.add (allowanceBound extra)
  exact nodesPoly.once.add (frontPoly.lift.add (startupBound.add (linkBound.add rest)))

variable {V : Type} [LinearOrder V] [Fintype V]

def dims (t B : ℕ) (td : NiceTD V) : Dims :=
  ⟨t,B,td.nodeCount,Fintype.card V,td.introEdges.card⟩

theorem limit_eq (t B : ℕ) (td : NiceTD V) (extra : ℕ) :
    (dims t B td).limit extra = td.nodeCount*2^attemptBits (t+1) +
      (overheadLimit t td + walkLimit t B td extra) := rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth.outlinePoly
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth.frontPoly
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth.orientationPoly
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth.startupBound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth.linkBound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth.limitBound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth.limit_eq
