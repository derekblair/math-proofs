import HasseDivisionSchedule
import HasseConstantSpan
import HasseAdjacentChecks

/-! A constant-span check at the actual post-probe cursor. The index
in the local division is measured from dispatch, whereas the cursor and
the independent checks use absolute time. No word list is expanded by
the test. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
variable {I : Input} {keep : ℕ → Bool}

private def single (n : ℕ) (xs : List Strip) : Bool :=
  match xs with
  | [.repeated m z] => decide (m = n ∧ z = 793)
  | _ => false

private theorem flat {n : ℕ} {xs : List Strip} (ok : single n xs = true) :
    xs.flatMap Strip.words = List.replicate n 793 := by
  unfold single at ok
  split at ok <;> try contradiction
  obtain ⟨rfl,rfl⟩ := of_decide_eq_true ok
  rw [List.flatMap_singleton,Strip.words]

def accepts (p : Recorder I keep) (k : ℕ) : Bool :=
  match Passage.constant p (right k-left k) with
  | none => false
  | some a => p.state.acc.steps == left k && single (right k-left k) a.parts

theorem accepts_of_constant {p : Recorder I keep} {k : ℕ} {a : Passage p}
    (time : p.state.acc.steps = left k)
    (hit : Passage.constant p (right k-left k) = some a)
    (parts : a.parts = [.repeated (right k-left k) 793]) : accepts p k = true := by
  rw [accepts,hit]
  simp [time,parts,single]

/-- The same compiled edge is obtained by an independent inspection
at any depth. Acceptance concerns the original machine, with all
parked tapes present, even though the local prediction only uses the
two arithmetic inputs. -/
theorem live (p : Recorder I keep) (k : ℕ) (h : k < 49) (ok : accepts p k = true)
    (depth j : ℕ) (lt : j < right k-left k) :
    ∃ x, inspectAt I depth (left k+j) = some x ∧ CompiledAt I (left k+j) x ∧
      x.code = 793 ∧ (localWords width)[left k+j-entry k]? = some x.code ∧
      (allCodes I)[left k+j]? = some x.code := by
  unfold accepts at ok
  cases pass : Passage.constant p (right k-left k) with
  | none => rw [pass] at ok; contradiction
  | some a =>
    rw [pass,Bool.and_eq_true,beq_iff_eq] at ok
    have words := flat ok.2
    have time := a.duration
    rw [words,List.length_replicate] at time
    obtain ⟨x,hit,step,word⟩ := a.inspect depth j (by omega)
    have code := a.at_step j (by omega)
    rw [words,List.getElem?_replicate_of_lt lt] at word
    rw [(capture_all I).1,words,List.getElem?_replicate_of_lt lt] at code
    have eq := (Option.some.inj word).symm
    refine ⟨x,?_,?_,eq,?_,?_⟩
    · rwa [← ok.1]
    · rwa [← ok.1]
    · rw [eq,local_word k j h lt]
    · rw [← ok.1,eq,code]

def cut (k j : ℕ) := left k + (right k-left k)*j/32

theorem increasing (k : ℕ) : Monotone (cut k) := by
  intro i j le
  exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_left _ le)) _

theorem endpoints (k : ℕ) (h : k < 49) : cut k 0 = left k ∧ cut k 32 = right k := by
  have lt := (address k h).2.2.2.2.1
  constructor
  · rw [cut,Nat.mul_zero,Nat.zero_div,Nat.add_zero]
  · rw [cut,Nat.mul_div_cancel _ (by decide : 0 < 32),Nat.add_sub_of_le lt.le]

theorem checked (p : Recorder I keep) (k : ℕ) (h : k < 49) (ok : accepts p k = true)
    (a b : ℕ) :
    Tandem.checkRanges I a b (fun _ => 793) (Tandem.adjacent (cut k) 32) = true := by
  obtain ⟨lo,hi⟩ := endpoints k h
  rw [Tandem.check_adjacent _ _ _ _ (increasing k),lo,hi,Tandem.check_interval]
  intro i l r
  obtain ⟨x,_,_,word,_,code⟩ := live p k h ok a (i-left k) (by omega)
  rwa [Nat.add_sub_of_le l,word] at code

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps
