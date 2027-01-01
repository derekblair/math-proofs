import HasseAffineControl
import HasseAffineLength
import HasseWitnessLiteral

/-! Execute the original paired code from its encoded input. No
interpolation schedule, width, call cost, sample table, subtotal
or target output is supplied to the interpreter. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

abbrev MachineState (A : Type) := State Bus (Label pairedBody.Lbl) A
abbrev Stop := Label pairedBody.Lbl → File Bus → Bool

def boot (I : Input) : File Bus :=
  [(.source, (encodeInput I).map fun b => (b,Span.one))]

theorem boot_eq (I : Input) : memory (boot I) 0 = slots (encodeInput I) [] [] [] := by
  have raw (xs : List Bool) : bitsAt 0 (xs.map fun b => (b,Span.one)) = xs := by
    induction xs with
    | nil => rfl
    | cons b xs ih => exact congrArg (b :: ·) ih
  funext k
  cases k with
  | source => exact raw (encodeInput I)
  | _ => rfl

def executeTiles {A : Type} (I : Input) (depth fuel : ℕ) (stop : Stop)
    (observe : A → Tile → A) (a : A) : MachineState A :=
  walk pairedCode pairedMatch depth observe stop fuel ⟨some .header,boot I,a⟩

/-- Even a budget exhaustion has a precise meaning. The last
configuration is the start of the as yet unobserved suffix. -/
theorem execute_prefix {A : Type} (I : Input) (depth fuel : ℕ) (stop : Stop)
    (observe : A → Tile → A) (a : A) :
    let r := executeTiles I depth fuel stop observe a
    ∃ (xs : List Tile) (tail : List PairedEdge),
      xs.foldl observe a = r.acc ∧
      allCodes I = xs.flatMap Tile.expand ++ codes tail ∧
      Replay.Linked pairedCode (cfg r.pc (memory r.stacks 0)) tail
        (cfg none (slots [] [] [] (encodeCount (count I)))) := by
  let s : MachineState A := ⟨some .header,boot I,a⟩
  obtain ⟨xs,pre,acc⟩ := walk_ok pairedCode pairedMatch depth observe stop fuel s
  have full := (paired_log I).1
  rw [← boot_eq I] at full
  obtain ⟨tail,split,more⟩ := pre.cut full
  exact ⟨xs,tail,acc,split,more⟩

theorem execute_halt {A : Type} (I : Input) (depth fuel : ℕ) (stop : Stop)
    (observe : A → Tile → A) (a : A)
    (halt : (executeTiles I depth fuel stop observe a).pc = none) :
    let r := executeTiles I depth fuel stop observe a
    memory r.stacks 0 = slots [] [] [] (encodeCount (count I)) ∧
    ∃ xs : List Tile, xs.foldl observe a = r.acc ∧
      xs.flatMap Tile.expand = allCodes I ∧
      validate I (encodeCount (count I)) ((xs.flatMap Tile.expand).map Item.one) = true := by
  obtain ⟨xs,tail,acc,split,more⟩ := execute_prefix I depth fuel stop observe a
  rw [halt] at more
  cases tail with
  | nil =>
    rw [show codes [] = [] from rfl,List.append_nil] at split
    rw [Replay.Linked] at more
    exact ⟨congrArg (fun c => c.stk) more, xs, acc, split.symm,
      (literal_iff I _ _).mpr ⟨rfl,split.symm⟩⟩
  | cons e es =>
    have bad := more.2.1
    cases bad

/-- The numerical comparison comes *after* execution. -/
theorem execute_time (I : Input) (depth fuel : ℕ) (stop : Stop)
    (halt : (executeTiles I depth fuel stop charge 0).pc = none) :
    (executeTiles I depth fuel stop charge 0).acc = pairedTicks I := by
  obtain ⟨_,xs,acc,words,_⟩ := execute_halt I depth fuel stop charge 0 halt
  rw [← acc,charge_eq,zero_add,words,(capture_all I).2]

def throughHalt (I : Input) (depth fuel : ℕ) :=
  executeTiles I depth fuel (fun _ _ => false) charge 0

/-- Retain the compressed actions in reverse order. For a streaming
observer use throughHalt or executeTiles. -/
def transcript (I : Input) (depth fuel : ℕ) :=
  executeTiles I depth fuel (fun _ _ => false) (fun xs x => x :: xs) ([] : List Tile)

theorem transcript_exact (I : Input) (depth fuel : ℕ)
    (halt : (transcript I depth fuel).pc = none) :
    (transcript I depth fuel).acc.reverse.flatMap Tile.expand = allCodes I := by
  obtain ⟨_,xs,acc,words,_⟩ := execute_halt I depth fuel (fun _ _ => false)
    (fun xs x => x :: xs) ([] : List Tile) halt
  have rev (ys zs : List Tile) :
      ys.foldl (fun acc y => y :: acc) zs = ys.reverse ++ zs := by
    induction ys generalizing zs with
    | nil => rfl
    | cons y ys ih =>
      rw [List.foldl_cons, ih, List.reverse_cons, List.append_assoc, List.singleton_append]
  unfold transcript
  rw [← acc,rev,List.append_nil,List.reverse_reverse,words]

end HasseCounting.Stack.SampleSweep.Segment.Witness
