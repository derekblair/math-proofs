import URMForestInput
import URMGrowthUniform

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
  exact ((scan_poly.add (signs.add ranks)).add words).add flags

/-- The actual trial counter is paid once per preparation. The unit
visit count is retained for the work still to be implemented. -/
theorem uniform_scans :
    ∃ k : ℕ, ∀ {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V}
      {G : SimpleGraph V}, td.RootValid G t → ∀ (B : ℕ) (a : Input V)
      (Q D : Finset (Sym2 V)) (selector : Bus (td.introEdges.card+1)),
      let n := Nat.log 2 td.introEdges.card + 1 + B
      let x := Forest.prepare t B td a Q D
      let p := x.value.result.value
      let z := walk n p.guard p.program.value selector
      let upper := ceiling k t ((Allocation.namedInput B td a Q D).length+B+2)
      (∀ i, x.gates + (p.visits + Allocation.cost x.value (z.unrank i)) ≤ upper) ∧
      (∀ M, x.gates + (p.visits + Allocation.cost x.value (z.rank M)) ≤ upper) := by
  have scans := trial_poly.times nodesPoly.once
  obtain ⟨k,h⟩ := scans.add ((limitBound 9).add (limitBound 6))
  refine ⟨k,?_⟩
  intro V ord fin t td G valid B a Q D selector
  obtain ⟨visits,lo,hi⟩ := Allocation.named_bounds valid B a Q D selector
  have extra : (Forest.prepare t B td a Q D).gates ≤
      trialLimit (t+1) * (td.nodeCount*2^attemptBits (t+1)) := by
    have bound := read_bound t B td.nodeCount (Fintype.card V) td.introEdges.card
      (Allocation.namedInput B td a Q D)
    change (Forest.prepare t B td a Q D).gates ≤
      (Forest.prepare t B td a Q D).value.result.value.visits * trialLimit (t+1) at bound
    rw [Forest.prepare_eq,mul_comm] at bound
    exact bound.trans (Nat.mul_le_mul_left _ visits)
  have both := (h (dims t B td)).trans (absorb k t _ _ (size_bound t B td a Q D))
  simp only [limit_eq] at both
  simp only [Forest.prepare_eq]
  constructor
  · intro i
    exact (Nat.add_le_add extra ((Nat.add_le_add visits (lo i)).trans
      (Nat.le_add_right _ _))).trans both
  · intro M
    exact (Nat.add_le_add extra ((Nat.add_le_add visits (hi M)).trans
      (Nat.le_add_left _ _))).trans both

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.scan_poly
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.trial_poly
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.uniform_scans
