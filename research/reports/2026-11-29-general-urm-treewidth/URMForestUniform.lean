import URMForestSavedInput

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open URMTreewidth Dense Linker Linker.Allocation.Growth

/-- The gate count of one scan is polynomial, including all individual
reachability matrices and the final loss test. -/
theorem scan_poly : PolyCost (fun p => scanLimit p.b) := by
  have m := ((fixed 6).times slotsPoly).add (fixed 1)
  have d := (((fixed 7).times slotsPoly).add (fixed 1)).log.add (fixed 1)
  have ports := m.times (fixed 2)
  have square := ports.times ports
  have startCost := square.times (((fixed 2).times d).add (fixed 1))
  have compareCost := m.times (((fixed 6).times (d.add (fixed 1))).add (fixed 1))
  have layers := m.times (square.times (fixed 5))
  have keep := startCost.add (m.times ((compareCost.add layers).add (fixed 1)))
  exact (keep.add (m.times (fixed 4))).add (fixed 1)

/-- There are v update rounds even for an empty compression log. -/
theorem replay_poly : PolyCost (fun p => replayPrice (7*p.b+1) (6*p.b+1) (depth p.b)) := by
  have m := ((fixed 6).times slotsPoly).add (fixed 1)
  have v := ((fixed 7).times slotsPoly).add (fixed 1)
  have d := v.log.add (fixed 1)
  have twice := (fixed 2).times d
  have mux := (fixed 3).times d
  have clear := (v.add m).times (twice.add (fixed 4))
  have port := ((fixed 2).times (m.times mux)).add ((twice.add (fixed 1)).add mux)
  have edits := (m.times (fixed 2)).times ((twice.add (fixed 2)).add mux)
  exact v.times ((clear.add port).add edits)

/-- All eligibility tests, both name encoders, the second incidence
mask and every ordered score comparison in a single round. -/
theorem command_poly : PolyCost (fun p => commandPrice (7*p.b+1) (6*p.b+1) (depth p.b)) := by
  have m := ((fixed 6).times slotsPoly).add (fixed 1)
  have v := ((fixed 7).times slotsPoly).add (fixed 1)
  have d := v.log.add (fixed 1)
  have wide := d.add (fixed 1)
  have cmp := (fixed 6).times wide
  have cell := (((fixed 6).times d).add (fixed 1)).add ((fixed 5).times wide)
  have touch := ((fixed 2).times (((fixed 2).times d).add (fixed 1))).add (fixed 2)
  have name := (fixed 1).add ((fixed 3).times d)
  have test := ((m.times touch).add ((m.times cell).add cmp)).add (fixed 3)
  have vertex := (v.times test).add (v.times name)
  have second := m.times (touch.add (fixed 1))
  have best := (m.times (cmp.add (fixed 3))).add (fixed 2)
  exact vertex.add (second.add ((m.times best).add (m.times name)))

theorem compression_poly :
    PolyCost (fun p => compressionPrice (7*p.b+1) (6*p.b+1) (depth p.b)) := by
  have m := ((fixed 6).times slotsPoly).add (fixed 1)
  have v := ((fixed 7).times slotsPoly).add (fixed 1)
  exact m.add ((v.times command_poly).add replay_poly)

/-- Pay for the full address tables, both ports of each occurrence
and the four padded columns at the largest reached dimensions. -/
theorem column_poly : PolyCost (fun p => columnPrice (7*p.b+1) (6*p.b+1) (depth p.b)) := by
  have m := ((fixed 6).times slotsPoly).add (fixed 1)
  have v := ((fixed 7).times slotsPoly).add (fixed 1)
  have d := v.log.add (fixed 1)
  have wide := d.add (fixed 1)
  have cell := (((fixed 6).times d).add (fixed 1)).add ((fixed 5).times wide)
  have bag := (v.add (fixed 1)).times (v.times cell)
  have edge := (m.add (fixed 1)).times (m.times cell)
  have lengths := (bag.add edge).add (v.times cell)
  have privateMask := ((fixed 2).times v).add m
  have member := v.times (((fixed 2).times d).add (fixed 3))
  have port := (((fixed 2).times (v.times cell)).add member).add ((fixed 3).times wide)
  have ports := (m.times (fixed 2)).times port
  have hit := ((fixed 2).times wide).add (fixed 2)
  have labels := v.times (v.times (hit.add ((fixed 3).times (d.add (fixed 3)))))
  have other := m.times (m.times (hit.add ((fixed 3).times (d.add (fixed 2)))))
  exact (((privateMask.add lengths).add ports).add labels).add ((fixed 3).times other)

/-- The sign circuit scans the bounded rank universe, including zero.
Use the same width for the guard and the new edge score. -/
theorem trial_poly : PolyCost (fun p => trialLimit p.b) := by
  have old := (fixed 6).times slotsPoly
  have m := old.add (fixed 1)
  have v := ((fixed 7).times slotsPoly).add (fixed 1)
  have d := v.log.add (fixed 1)
  have pins := (v.add m).times (((fixed 2).times d).add (fixed 3))
  have lost := ((fixed 2).times (pins.add (fixed 1))).add (fixed 3)
  have signs := (v.add (fixed 1)).times lost
  have cell := (((fixed 6).times d).add (fixed 1)).add ((fixed 5).times (d.add (fixed 1)))
  have ranks := (v.add m).times ((v.add m).times cell)
  have cmp := (fixed 6).times (d.add (fixed 1))
  have words := ((cmp.add ((fixed 3).times d)).add old).add (fixed 1)
  have flags := ((((fixed 2).times d).add (fixed 1)).add (fixed 6)).add (slotsPoly.times (fixed 2))
  have finish := compression_poly.add (signs.add (ranks.add column_poly))
  exact ((scan_poly.add finish).add words).add flags

/-- The extra words and admission circuits are polynomial in the bag
size. The number of rejected proposals is already in the visit count. -/
theorem code_poly : PolyCost (fun p => CodeGen.codeLimit p.b) := by
  have p := ((fixed 7).times slotsPoly).add (fixed 1)
  have d := p.log.add (fixed 1)
  have wide := d.add (fixed 1)
  have mask := p.times ((fixed 5).times d)
  have pulse := p.times (((fixed 10).times d).add (fixed 6))
  have cell := (((fixed 6).times d).add (fixed 1)).add ((fixed 5).times wide)
  have eq := ((fixed 2).times wide).add (fixed 1)
  have ranks := p.times ((((p.times cell).add eq).add (fixed 2)).add (fixed 1))
  have old := ((fixed 6).times d).add (fixed 2)
  have same := (((fixed 6).times wide).add old).add (fixed 2)
  have pair := (same.add (fixed 2)).add (fixed 1)
  have side := p.times (((p.times pair).add (fixed 2)).add (fixed 1))
  exact (mask.add pulse).add (((((slotsPoly.times (fixed 5)).add ranks).add side).add side).add (fixed 3))

theorem visit_poly : PolyCost (fun p => visitLimit p.b) := code_poly.add trial_poly

theorem traffic_poly : PolyCost (fun p => CodeGen.trafficLimit p.b) := by
  have positions := ((fixed 7).times slotsPoly).add (fixed 1)
  have d := positions.log.add (fixed 1)
  have row := ((fixed 5).times slotsPoly).add (((fixed 10).times slotsPoly).times d)
  have streams := (fixed 4).times ((positions.times d).add (fixed 2))
  have word := d.add (fixed 1)
  have bank := (fixed 4).times (word.add (positions.times word))
  exact ((fixed 4).times row).add (bank.add streams)

def tablePrice (b : ℕ) := 4 * (TableTape.transfers b + TableTape.insertTests b)

def scanPrice (b : ℕ) :=
  visitLimit b + CodeGen.trafficLimit b + 7 + tablePrice b + framedLimit b + 40

theorem tablePrice_poly : PolyCost (fun p => tablePrice p.b) := by
  have marked := keyPoly.add (fixed 1)
  have bits := (fixed 8).times marked
  have tests := ((fixed 4).times marked).add (fixed 2)
  exact (fixed 4).times (bits.add tests)

/-- The width charge applies to probes, raw pops, description rows
and both passes over child tables. Only probes enter the quadratic term. -/
theorem widthLimit_poly : PolyCost (fun p => TableTape.widthLimit p.b) := by
  have all := ((fixed 5).times (keyPoly.log.add (fixed 1))).times keyPoly
  obtain ⟨k,h⟩ := all
  refine ⟨k,fun p => ?_⟩
  exact (Nat.mul_le_mul_left (5*TableTape.probeWidth p.b)
    (Nat.sub_le (KeyBits.keyWidth p.b) (3*p.b+1))).trans (h p)

theorem rawLimit_poly : PolyCost (fun p => TableTape.Raw.gateLimit p.b) := by
  have d := (((fixed 7).times slotsPoly).add (fixed 1)).log.add (fixed 1)
  exact (((fixed 5).times d).times ((fixed 6).times slotsPoly)).add widthLimit_poly

theorem arithmeticLimit_poly : PolyCost (fun p => Stream.arithmeticLimit p.b) := by
  have d := (((fixed 7).times slotsPoly).add (fixed 1)).log.add (fixed 1)
  have tags := ((fixed 5).times d).times
    ((fixed 3).times (((fixed 6).times slotsPoly).add (fixed 2)))
  exact ((fixed 5).times rawLimit_poly).add tags

theorem scanPrice_poly : PolyCost (fun p => scanPrice p.b) :=
  ((((visit_poly.add traffic_poly).add (fixed 7)).add tablePrice_poly).add
    (arithmeticLimit_poly.add rawLimit_poly)).add (fixed 40)

theorem scanPrice_bound {b N visits gates : ℕ}
    (cost : gates ≤ visits * (visitLimit b + framedLimit b) +
      TableTape.widthLimit b * (N * 2^(attemptBits b + attemptBits b)))
    (cap : visits ≤ N * 2^attemptBits b) :
    gates + (visits * CodeGen.trafficLimit b + N * TableTape.layerLimit b * TableTape.transfers b +
        (16*N + 24*visits)) +
      (visits * 7 + N * TableTape.layerLimit b * TableTape.insertTests b) ≤
      scanPrice b * (N * 2^attemptBits b) +
        (tablePrice b + TableTape.widthLimit b) * (N * 2^(attemptBits b + attemptBits b)) := by
  have pos : 0 < (2 : ℕ)^attemptBits b := by positivity
  have nodes : N ≤ N * 2^attemptBits b := le_mul_of_one_le_right (Nat.zero_le _) pos
  have headers := Nat.add_le_add (Nat.mul_le_mul_left 16 nodes) (Nat.mul_le_mul_left 24 cap)
  apply le_trans (Nat.add_le_add
    (Nat.add_le_add (cost.trans (Nat.add_le_add_right
      (Nat.mul_le_mul_right (visitLimit b + framedLimit b) cap) _))
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right (CodeGen.trafficLimit b) cap)
        (le_refl (N * TableTape.layerLimit b * TableTape.transfers b))) headers))
    (Nat.add_le_add (Nat.mul_le_mul_right 7 cap)
      (le_refl (N * TableTape.layerLimit b * TableTape.insertTests b))))
  exact le_of_eq (by
    unfold scanPrice tablePrice TableTape.layerLimit TableTape.nodeLimit TableTape.collectionLimit
    ring)

/-- Each directional allowance already pays for the temporary tape.
Use the other direction's transfer allowance to cover framing and
payload carry, header pop and return tests for one walk. No second traversal is needed. -/
theorem transfer_reserve {m cap : ℕ} {α : Type} {x : Allocation.Run m}
    {z : Sequential.Measured α} (h : Allocation.cost x z ≤ cap) (visits : ℕ) :
    x.result.value.transfers ≤ visits + cap := by
  unfold Allocation.cost Producer.walkBill Producer.initialCost at h
  omega

theorem share_reserve {a c t x s l r : ℕ} (base : a+c ≤ s) (walk : x ≤ l) (tests : t ≤ r) :
    a+(c+t)+x ≤ s+(l+r) ∧ a+(c+t)+x ≤ s+(r+l) := by
  constructor <;> omega

/-- Add the per-node table allowance to the per-visit streams and
control, including the separate operand stack meter. Keep a unit per visit for the remaining unpriced work. -/
theorem uniform_scans :
    ∃ k : ℕ, ∀ {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V}
      {G : SimpleGraph V}, td.RootValid G t → ∀ (B : ℕ) (a : Input V)
      (Q D : Finset (Sym2 V)) (selector : Bus (td.introEdges.card+1)),
      let n := Nat.log 2 td.introEdges.card + 1 + B
      let x := framedPrepare t B td a Q D
      let p := x.value.result.value
      let z := walk n p.guard p.program.value selector
      let slots := td.nodeCount * TableTape.layerLimit (t+1)
      let paid := x.gates +
        (p.visits * CodeGen.trafficLimit (t+1) + slots * TableTape.transfers (t+1) +
          (16*td.nodeCount + 24*p.visits)) +
        (p.visits * 7 + slots * TableTape.insertTests (t+1) + p.transfers)
      let saved := savedPrepare t B td a Q D
      let upper := ceiling k t ((Allocation.namedInput B td a Q D).length+B+2)
      (∀ i, saved + (paid + (p.visits + Allocation.cost x.value (z.unrank i))) ≤ upper) ∧
      (∀ M, saved + (paid + (p.visits + Allocation.cost x.value (z.rank M))) ≤ upper) := by
  have twice := (tablePrice_poly.add widthLimit_poly).times nodesPoly.twice
  have scans := (scanPrice_poly.times nodesPoly.once).add twice
  have work := scans.add ((limitBound 9).add (limitBound 6))
  obtain ⟨k,h⟩ := (savedFactor_poly.times nodesPoly.once).add work
  refine ⟨k,?_⟩
  intro V ord fin t td G valid B a Q D selector
  obtain ⟨visits,lo,hi⟩ := Allocation.named_bounds valid B a Q D selector
  have bound := (framedPrepare_bounds valid B a Q D).1
  simp only [framedPrepare_eq valid] at bound
  have saved := savedPrepare_bound valid B a Q D
  have extra := scanPrice_bound (b := t+1) (N := td.nodeCount) bound visits
  have both := (h (dims t B td)).trans (absorb k t _ _ (size_bound t B td a Q D))
  simp only [limit_eq] at both
  simp only [framedPrepare_eq valid]
  let cap := td.nodeCount * 2^attemptBits (t+1)
  constructor
  · intro i
    have spare := transfer_reserve (hi (fun _ => false)) cap
    have walkCost := (share_reserve extra (Nat.add_le_add visits (lo i)) spare).1
    exact (Nat.add_le_add saved walkCost).trans both
  · intro M
    have spare := transfer_reserve (lo (fun _ => false)) cap
    have walkCost := (share_reserve extra (Nat.add_le_add visits (hi M)) spare).2
    exact (Nat.add_le_add saved walkCost).trans both

/-- Use all three totals and the saved-operand charge from one preparation. Unary tables
are scanned even when the node generates no rank codes. -/
theorem uniform_metered :
    ∃ k : ℕ, ∀ {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V}
      {G : SimpleGraph V}, td.RootValid G t → ∀ (B : ℕ) (a : Input V)
      (Q D : Finset (Sym2 V)) (selector : Bus (td.introEdges.card+1)),
      let n := Nat.log 2 td.introEdges.card + 1 + B
      let x := framedPrepare t B td a Q D
      let p := x.value.result.value
      let z := walk n p.guard p.program.value selector
      let paid := x.gates + x.traffic + x.control
      let saved := savedPrepare t B td a Q D
      let upper := ceiling k t ((Allocation.namedInput B td a Q D).length+B+2)
      (∀ i, saved + (paid + (p.visits + Allocation.cost x.value (z.unrank i))) ≤ upper) ∧
      (∀ M, saved + (paid + (p.visits + Allocation.cost x.value (z.rank M))) ≤ upper) := by
  obtain ⟨k,h⟩ := uniform_scans
  refine ⟨k,?_⟩
  intro V ord fin t td G valid B a Q D selector
  obtain ⟨lo,hi⟩ := h valid B a Q D selector
  obtain ⟨_,traffic,control⟩ := framedPrepare_bounds valid B a Q D
  have cost := Nat.add_le_add
    (Nat.add_le_add (le_refl (framedPrepare t B td a Q D).gates) traffic) control
  exact ⟨fun i => (Nat.add_le_add_left (Nat.add_le_add_right cost _) (savedPrepare t B td a Q D)).trans (lo i),
    fun M => (Nat.add_le_add_left (Nat.add_le_add_right cost _) (savedPrepare t B td a Q D)).trans (hi M)⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.scan_poly
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.replay_poly
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.command_poly
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.compression_poly
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.column_poly
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.trial_poly
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.code_poly
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.visit_poly
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.traffic_poly
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.tablePrice_poly
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.widthLimit_poly
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.rawLimit_poly
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.arithmeticLimit_poly
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.scanPrice_poly
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.scanPrice_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.transfer_reserve
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.share_reserve
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.uniform_scans
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.uniform_metered
