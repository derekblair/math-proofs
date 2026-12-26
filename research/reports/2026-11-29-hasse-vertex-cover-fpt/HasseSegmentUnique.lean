import HasseSegmentComplete

/-! Exact schedules must name the successful trials in order and give
their natural subtotals. These fields fix all the cut stores. The time
to any such store is unique because the remaining run terminates. -/
namespace HasseCounting.Stack

theorem Trace.halt_length {K L : Type} [DecidableEq K] {P : Program K L}
    {i : Option L} {s t u : Store K} {a b : ℕ}
    (left : Trace P i s none t a) (right : Trace P i s none u b) : a = b := by
  induction a generalizing i s b with
  | zero =>
    cases left
    cases right
    rfl
  | succ a ih =>
    cases left with
    | step e tail =>
      cases right with
      | step f rest =>
        rw [e] at f
        cases f
        exact congrArg Nat.succ (ih tail rest)

namespace SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

/-- Recompute the accumulator without calling the full grid solver
or projecting a possibly wrapped bit word. -/
def contribution (I : Input) (j : ℕ) : ℕ :=
  let c := Points.order I j
  ConvolutionReplay.sparseValue c * ∏ i, (Exec.tally c i).factorial

theorem contribution_eq (I : Input) (j : ℕ) :
    contribution I j = Ctrl.fixedNat (Points.order I j) := by
  apply Nat.cast_injective (R := ℚ)
  rw [Ctrl.fixedNat_eq, ← ConvolutionReplay.term_eq]
  simp only [contribution, ConvolutionReplay.term, Nat.cast_mul, Nat.cast_prod,
    ConvolutionReplay.sparseValue_eq]

def partialSum (I : Input) (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, if Loop.valid I i then contribution I i else 0

theorem partialSum_eq (I : Input) : partialSum I = Loop.subtotal I := by
  funext j
  simp only [partialSum, Loop.subtotal, contribution_eq, Points.order]

structure Schedule where
  word : List Bool
  last : ℕ
  cuts : List Cut

/-- Checking the natural values rules out aliases that differ by a
multiple of the word modulus. The two replays still check all stacks. -/
def canonical (I : Input) (w : Schedule) : Bool :=
  let js := Loop.indices I
  w.cuts.map Cut.index == js && w.cuts.map Cut.acc == js.map (partialSum I) &&
    both I w.word w.last w.cuts

theorem canonical_iff (I : Input) (w : Schedule) :
    canonical I w = true ↔
      (w.cuts.map Cut.index = Loop.indices I ∧
        w.cuts.map Cut.acc = (Loop.indices I).map (Loop.subtotal I)) ∧
      both I w.word w.last w.cuts = true := by
  simp only [canonical, Bool.and_eq_true, beq_iff_eq, partialSum_eq]

private theorem cut_eq {d e : Cut} (a : d.steps = e.steps) (b : d.index = e.index)
    (c : d.acc = e.acc) : d = e := by
  cases d
  cases e
  congr 1 <;> assumption

private theorem same_before (I : Input) {d e : Cut} (b : d.index = e.index)
    (c : d.acc = e.acc) : before I d = before I e := by
  cases d
  cases e
  dsimp only at b c
  subst_vars
  rfl

/-- The two sparse lists may have different orders and need not use
the same empty-stack entries. Equality of their stores suffices. -/
theorem replay_unique {L : Type} {P : Program Bus (Label L)}
    (site : Site P pairedInterpolation) (I : Input) (y : List Bool)
    (extra : ℕ) {cost : Cut → ℕ} (hc : Clock I cost) {last last' : ℕ}
    {ds es : List Cut} {pc : Option (Label L)} {v w : Replay.Cells Bus}
    (same : Replay.store v = Replay.store w)
    (idx : ds.map Cut.index = es.map Cut.index) (acc : ds.map Cut.acc = es.map Cut.acc)
    (a : replay site I y extra last ds pc v = true)
    (b : replay site I y extra last' es pc w = true) :
    last = last' ∧ ds = es := by
  induction ds generalizing es pc v w with
  | nil =>
    cases es with
    | cons => simp at idx
    | nil =>
      have left := replay_trace site I y extra last [] pc v hc a
      have right := replay_trace site I y extra last' [] pc w hc b
      rw [same] at left
      exact ⟨by simpa [outside] using left.halt_length right, rfl⟩
  | cons d ds ih =>
    cases es with
    | nil => simp at idx
    | cons e es =>
      simp only [List.map_cons, List.cons.injEq] at idx acc
      have stores := same_before I idx.1 acc.1
      have words : resultWord I d = resultWord I e := by
        unfold resultWord
        rw [idx.1]
      simp only [replay, Bool.and_eq_true, atCall_iff] at a b
      obtain ⟨⟨⟨⟨used, entry⟩, valid⟩, start⟩, ta⟩ := a
      obtain ⟨⟨⟨⟨used', entry'⟩, _⟩, start'⟩, tb⟩ := b
      have left := (Replay.run_trace P (d.steps+extra) pc v).2
      have right := (Replay.run_trace P (e.steps+extra) pc w).2
      rw [used, Nat.sub_zero, entry, start, same] at left
      rw [used', Nat.sub_zero, entry', start', ← stores] at right
      have tail := replay_trace site I y extra last ds _ _ hc ta
      rw [Replay.store_write, start] at tail
      have suffix := ((hc d valid).trace site.placed).append tail
      have time := (left.append suffix).halt_length (right.append suffix)
      have steps : d.steps = e.steps := Nat.add_right_cancel (Nat.add_left_cancel time)
      have rest := ih (es := es) (pc := some site.next)
        (v := Replay.write (.work .out) (resultWord I d)
          (Replay.run P (d.steps+extra) pc v).2.2)
        (w := Replay.write (.work .out) (resultWord I e)
          (Replay.run P (e.steps+extra) pc w).2.2)
        (by rw [Replay.store_write, Replay.store_write, start, start', stores, words])
        idx.2 acc.2 ta tb
      exact ⟨rest.1, by rw [cut_eq steps idx.1 acc.1, rest.2]⟩

theorem canonical_unique (I : Input) {u v : Schedule}
    (a : canonical I u = true) (b : canonical I v = true) : u = v := by
  obtain ⟨⟨idx, acc⟩, left⟩ := (canonical_iff I u).mp a
  obtain ⟨⟨idx', acc'⟩, right⟩ := (canonical_iff I v).mp b
  have word := (both_cutoffs left).1.trans (both_cutoffs right).1.symm
  simp only [both, Bool.and_eq_true] at left right
  have first := left.1
  rw [word] at first
  obtain ⟨_, clock, _, _⟩ := clock_exists I I.n (hasseCover_at_most_n I)
  obtain ⟨last, cuts⟩ := replay_unique pairedSite I v.word 0 clock (pc := some .header)
    (v := Replay.initial Private (encodeInput I)) (w := Replay.initial Private (encodeInput I))
    (last := u.last) (last' := v.last) rfl (idx.trans idx'.symm) (acc.trans acc'.symm)
    first right.1
  cases u
  cases v
  congr 1 <;> assumption

/-- There is exactly one accepted record of the word, final segment,
and all triples of ordinary steps, tuple index and subtotal. -/
theorem canonical_existsUnique (I : Input) (pos : 0 < (Exec.core I).length)
    (lt : (Exec.core I).length < I.n) : ∃! w, canonical I w = true := by
  obtain ⟨last, ds, idx, acc, ok⟩ := complete I pos lt
  let w : Schedule := ⟨encodeCount (count I), last, ds⟩
  have good := (canonical_iff I w).mpr ⟨⟨idx, acc⟩, ok⟩
  exact ⟨w, good, fun _ h => canonical_unique I h good⟩

end SampleSweep.Segment
end HasseCounting.Stack
