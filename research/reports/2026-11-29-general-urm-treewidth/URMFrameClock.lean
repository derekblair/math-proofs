import URMFrameCapacity

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame
/-- Rebuild the depth stack while appending its marks to a clock.
A step consumes one mark and pushes two. -/
def spread : List Bool → Pair → Pair
  | [], s => { s with cost := s.cost+1 }
  | _::ds, s => spread ds ⟨true::s.first,true::s.second,s.cost+7⟩

theorem spread_eq (d i j p : ℕ) :
    spread (marks d) ⟨marks i,marks j,p⟩ =
      ⟨marks (i+d),marks (j+d),p+7*d+1⟩ := by
  induction d generalizing i j p with
  | zero => simp [marks,spread]
  | succ d ih =>
    rw [marks_succ,spread,← marks_succ i,← marks_succ j,ih]
    rw [show i+1+d = i+d.succ by omega,show j+1+d = j+d.succ by omega,
      show p+7+7*d+1 = p+7*d.succ+1 by omega]

def tick (s : Pair) := spread s.first ⟨[],s.second,s.cost⟩

theorem tick_eq (d j p : ℕ) :
    tick ⟨marks d,marks j,p⟩ = ⟨marks d,marks (j+d),p+7*d+1⟩ := by
  have h := spread_eq d 0 j p
  rw [zero_add] at h
  exact h

/-- Two mask bits and one depth word for each occupied or vacant
slot. A stop on the slot stack separates this loop from edge tags. -/
def masks : List Bool → Pair → Pair
  | [], s => { s with cost := s.cost+1 }
  | _::bs, s =>
    let z := tick s
    masks bs ⟨z.first,true::true::z.second,z.cost+7⟩

theorem masks_eq (b d j p : ℕ) :
    masks (marks b) ⟨marks d,marks j,p⟩ =
      ⟨marks d,marks (j+b*(2+d)),p+b*(7*d+8)+1⟩ := by
  induction b generalizing j p with
  | zero => simp [marks,masks]
  | succ b ih =>
    rw [marks_succ,masks,tick_eq]
    simp only [← marks_succ,ih]
    rw [show j+d+1+1+b*(2+d) = j+b.succ*(2+d) by ring,
      show p+7*d+1+7+b*(7*d+8)+1 = p+b.succ*(7*d+8)+1 by ring]

/-- Two endpoints, one rank and one flag per edge. No inspection
of any of the bits that will occupy those positions. -/
def edges : List Bool → Pair → Pair
  | [], s => { s with cost := s.cost+1 }
  | _::vs, s =>
    let z := tick (tick (tick s))
    edges vs ⟨z.first,true::z.second,z.cost+5⟩

theorem edges_eq (v d j p : ℕ) :
    edges (marks v) ⟨marks d,marks j,p⟩ =
      ⟨marks d,marks (j+v*(1+3*d)),p+v*(3*(7*d+1)+5)+1⟩ := by
  induction v generalizing j p with
  | zero => simp [marks,edges]
  | succ v ih =>
    rw [marks_succ,edges,tick_eq,tick_eq,tick_eq]
    simp only [← marks_succ,ih]
    rw [show j+d+d+d+1+v*(1+3*d) = j+v.succ*(1+3*d) by ring,
      show p+7*d+1+7*d+1+7*d+1+5+v*(3*(7*d+1)+5)+1 =
        p+v.succ*(3*(7*d+1)+5)+1 by ring]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.spread_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.tick_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.masks_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.edges_eq
