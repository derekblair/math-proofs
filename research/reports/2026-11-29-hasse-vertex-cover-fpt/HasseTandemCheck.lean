import HasseFirstMismatch
import HasseTandemHalt

/-! Test a function of the absolute position against every action.
The expected end is compared only after both cursors have halted.
Predictions affect the comparison counter and hence possibly the next
block size. Both cursors always execute the original program. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.Tandem
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

variable {I : Input}

def checkBlock (p : Tandem I) (depth n : ℕ) (want : ℕ → ℕ) :=
  p.block depth n (.words (compareOne want)) (p.time,true)

/-- A clipped block can be correct but is never credited as a complete
block. The returned counter and flag distinguish these cases. -/
theorem check_block (p : Tandem I) (depth n : ℕ) (want : ℕ → ℕ) :
    (p.checkBlock depth n want).2 = (p.time+n,true) ↔
      p.time+n ≤ pairedTicks I ∧
        ∀ j < n, (allCodes I)[p.time+j]? = some (want (p.time+j)) := by
  let xs := ((allCodes I).drop p.time).take n
  have len : xs.length = min n (pairedTicks I-p.time) := by
    unfold xs
    rw [List.length_take,List.length_drop,(capture_all I).2]
  have le : p.time ≤ pairedTicks I := p.lead.valid.le.trans_eq (paired_log I).2
  have atPos (j : ℕ) (lt : j < n) : xs[j]? = (allCodes I)[p.time+j]? := by
    unfold xs
    rw [List.getElem?_take_of_lt lt,List.getElem?_drop]
  rw [checkBlock,block_words]
  change xs.foldl (compareOne want) (p.time,true) = _ ↔ _
  rcases first_mismatch want p.time xs with ⟨pass,all⟩ | ⟨j,lt,bad,_,miss⟩
  · rw [pass]
    constructor
    · intro eq
      have size : p.time+xs.length = p.time+n := congrArg Prod.fst eq
      refine ⟨by omega,?_⟩
      intro j hj
      rw [← atPos j hj]
      exact all j (by omega)
    · rintro ⟨fits,_⟩
      rw [show xs.length = n by omega]
  · rw [bad]
    constructor
    · intro eq
      exact (Bool.false_ne_true (congrArg Prod.snd eq)).elim
    · rintro ⟨_,ok⟩
      have hj : j < n := by omega
      exact (miss ((atPos j hj).trans (ok j hj))).elim

def checkRest (p : Tandem I) (depth : ℕ) (width : ℕ → ℕ) (want : ℕ → ℕ) :=
  p.finish depth (fun (a : ℕ × Bool) => width a.1) (.words (compareOne want)) (p.time,true)

/-- The counter gives the actual end or the first bad absolute position,
even when it is the last transition before halt. -/
theorem check_rest (p : Tandem I) (depth : ℕ) (width want : ℕ → ℕ) :
    let r := p.checkRest depth width want
    let xs := (allCodes I).drop p.time
    (r.2 = (pairedTicks I,true) ∧ Agrees want p.time xs xs.length) ∨
      ∃ j < xs.length, r.2 = (p.time+j,false) ∧ Agrees want p.time xs j ∧
        (allCodes I)[p.time+j]? ≠ some (want (p.time+j)) := by
  have le : p.time ≤ pairedTicks I := p.lead.valid.le.trans_eq (paired_log I).2
  have endPos : p.time+((allCodes I).drop p.time).length = pairedTicks I := by
    rw [List.length_drop,(capture_all I).2,Nat.add_sub_of_le le]
  dsimp only [checkRest]
  rw [finish_words]
  have spec := first_mismatch want p.time ((allCodes I).drop p.time)
  simp only [endPos,List.getElem?_drop] at spec
  exact spec

def verify (I : Input) (depth : ℕ) (width want : ℕ → ℕ) (stop : ℕ) : Bool :=
  let r := (start I).checkRest depth width want
  r.1.time == stop && r.2.2

/-- Acceptance requires the correct time and the exact action of every
compiled step. The independent lookup depth is arbitrary. -/
theorem verify_iff (I : Input) (depth lookup : ℕ) (width want : ℕ → ℕ) (stop : ℕ) :
    verify I depth width want stop = true ↔
      pairedTicks I = stop ∧ ∀ i < pairedTicks I, ∃ x,
        inspectAt I lookup i = some x ∧ CompiledAt I i x ∧ x.code = want i := by
  have zero : (start I).time = 0 := rfl
  have stopAt := ((start I).finish_spec depth (fun (a : ℕ × Bool) => width a.1)
    (.words (compareOne want)) (0,true)).1
  simp only [verify,checkRest,Bool.and_eq_true,beq_iff_eq,zero]
  rw [stopAt,finish_words,zero,List.drop_zero,compare_ok,(capture_all I).2]
  apply and_congr_right
  intro _
  constructor
  · intro all i lt
    obtain ⟨x,hit,step,word⟩ := inspect_compiled I lookup i lt
    have expected := all i lt
    rw [Nat.zero_add] at expected
    exact ⟨x,hit,step,Option.some.inj (word.symm.trans expected)⟩
  · intro ok i lt
    obtain ⟨x,hit,_,code⟩ := ok i lt
    obtain ⟨y,other,_,word⟩ := inspect_compiled I lookup i lt
    have same := Option.some.inj (hit.symm.trans other)
    rw [Nat.zero_add,← code,same,word]

end HasseCounting.Stack.SampleSweep.Segment.Witness.Tandem
