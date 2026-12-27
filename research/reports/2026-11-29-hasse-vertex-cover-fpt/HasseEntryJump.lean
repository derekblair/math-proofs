import HasseEntrySamples
import HasseEntryScale

/-! Between the unary scale and the last loop, use signed integers in
place of padded words. The replay keeps the sparse store returned by
the interpreter, including any stacks belonging to its caller. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

variable {L : Type} {P : Program Bus L}

def entryFront (site : Site P pairedInterpolation) (I : Input) (d : Cut) :=
  Replay.run P (entryFrontTicks I.n) (some site.beginAt) (callCells I d)

def clearScale (v : Replay.Cells Bus) : Replay.Cells Bus :=
  Replay.write (slot .grid) [] (Replay.write (slot .mask) [] (Replay.write (slot .base) [] v))

theorem clear_scale (site : Site P pairedInterpolation) (I : Input)
    (h : (Exec.core I).length = 0) (d : Cut) :
    Replay.store (clearScale (entryFront site I d).2.2) = before I d := by
  obtain ⟨l, tr⟩ := entry_scale_trace site I h d
  obtain ⟨u, store, run⟩ := Replay.follow tr (callCells I d) (callCells_eq I d) 0
  rw [Nat.zero_add] at run
  change Replay.run P (entryFrontTicks I.n) (some site.beginAt) (callCells I d) =
    (0, some l, u) at run
  simp only [entryFront, run, clearScale, Replay.store_write, store]
  funext x
  cases x with
  | work y =>
    cases y with
    | reg z => cases z <;> rfl
    | _ => rfl
  | _ => rfl

structure EntryJump where
  ticks : ℕ
  marks : ℕ
  cells : Replay.Cells Bus

/-- The only inputs are the number of labels and the live cells.
Charge the two sign passes from the unreduced operands. Leave the
entire final loop to the original program, including its empty test. -/
def jumpScale (n : ℕ) (v : Replay.Cells Bus) : EntryJump :=
  let s := Replay.store v
  let m := (s (slot .base)).length
  let G := (s (slot .grid)).length
  let ts := maskPoints (s (slot .mask))
  let k := ts.length
  let W := 8*(m*(n+1))^3
  let w := Points.interpWidth n
  let pair := entryPair n ts
  let division := (pair.1 / pair.2).toNat
  let solve := k * zeroBase W n + (9*W+15)*ts.sum
  let reconstructCost := pairTicks k W w pair
  let ticks := finishCost m n + sweepCharge G W k ts.sum + solve + (reconstructCost - (k+1))
  let out := Replay.write (.work .out) (enc w division) (clearScale v)
  ⟨ticks, k, Replay.write (lag .kn) (unary k) out⟩

private theorem sizes (I : Input) (h : (Exec.core I).length = 0) :
    (Reader.retained I).length = I.n+49 ∧
      (Reader.retained I).sum = (I.n+49)*(I.n+49+1)/2 := by
  rw [← Reader.tableNodes_eq, h, Reader.zero_node_count, Reader.zero_node_sum]
  exact ⟨rfl, rfl⟩

private theorem word_eq (I : Input) (d : Cut) :
    enc (Points.interpWidth I.n) (Cons.interpNat (Points.order I d.index)) = resultWord I d := by
  have eq : ConvolutionReplay.sparseValue (Points.order I d.index) =
      Cons.interpNat (Points.order I d.index) := by
    apply Nat.cast_injective (R := ℚ)
    rw [ConvolutionReplay.sparseValue_eq, ConvolutionReplay.orderValue_eq, Cons.interpNat_eq]
    simp only [Cons.tally_census]
  rw [resultWord, eq]

/-- Equality includes all the scratch stacks. The elapsed time includes
every transition from entry until the first test of the final loop. -/
theorem entry_jump (site : Site P pairedInterpolation) (I : Input)
    (h : (Exec.core I).length = 0) (d : Cut) (valid : Valid I d) :
    let j := jumpScale I.n (entryFront site I d).2.2
    j.marks = I.n+49 ∧
    Replay.store j.cells = Replay.store (drainCells I d (I.n+49)) ∧
    entryFrontTicks I.n + j.ticks + (I.n+49+1) = literalCost I d := by
  let s := Replay.store (entryFront site I d).2.2
  obtain ⟨_, _, mask, grid, base⟩ := entry_scale site I h d
  change maskPoints (s (slot .mask)) = Reader.retained I at mask
  change s (slot .grid) = unary (I.n+49) at grid
  change s (slot .base) = unary (Reader.scale 0) at base
  obtain ⟨_, _, quotient, signs⟩ := entry_pair I h d.index valid.2
  obtain ⟨len, total⟩ := sizes I h
  have wide : 8*(Reader.scale 0*(I.n+1))^3 = Reader.pairWidth 0 I.n := rfl
  dsimp only [s] at mask grid base
  dsimp only [jumpScale]
  rw [mask, grid, base, length_unary, length_unary, wide, quotient, signs, len, total]
  refine ⟨rfl, ?_, ?_⟩
  · rw [Replay.store_write, Replay.store_write, clear_scale site I h d, word_eq,
      drainCells_eq] <;> rfl
  · obtain ⟨_, _, _, back⟩ := record_drain I d valid
    have enough := back.bound
    rw [len, suffixTicks, reconstructionTicks, h, Reader.zero_node_count] at enough
    change I.n+49+1 ≤ Lagrange.positiveTicks (I.n+49) (Reader.pairWidth 0 I.n)
      (Points.interpWidth I.n) at enough
    rw [Nat.add_assoc (entryFrontTicks I.n), Nat.add_assoc _ (_ - _) _,
      Nat.sub_add_cancel enough,
      literalCost_eq (empty_clock I h) valid, zero_interpolation I h, antichain_interpolation]
    have scale : Reader.scale 0 = 66283 := rfl
    have widthEq : Reader.pairWidth 0 I.n = 8*(66283*(I.n+1))^3 := rfl
    rw [widthEq, scale]
    dsimp only [entryFrontTicks, entryGridTicks, antichainInterpolation, Points.interpWidth]
    ac_rfl

end HasseCounting.Stack.SampleSweep.Segment
