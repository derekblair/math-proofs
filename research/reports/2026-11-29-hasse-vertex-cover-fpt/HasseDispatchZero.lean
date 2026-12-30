import HasseDispatchHalt
import HasseDispatchLater

/-! The first zero word of the first sample. Every successful test
transfers one mark, then the body writes a zero. Locate both edges
in the original transcript, including the last pair before the
empty test. These are predictions for the native observations. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Dispatch.Sweep.Zero
open Reg Replay Replay.Actions
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
section
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

def digits : Flow Reg := .loop (timesCode pw base) (put z false)

/-- The sample point is already on its own stack. The remaining
    points stay in the bank while we prepare the zero word. -/
def file (W j : ℕ) : Store Reg :=
  (bank (context [0]) (W-j) 49 (pending 1) List.nil)[point ↦ unary 49]
    [base ↦ unary j][z ↦ List.replicate j false]

def middle (W j : ℕ) : Store Reg :=
  (file W (j+1))[z ↦ List.replicate j false]

end

private theorem head_bit {W j : ℕ} (lt : j < W) :
    file W j pw = true :: unary (W-(j+1)) := by
  change unary (W-j) = _
  rw [show W-j = W-(j+1)+1 by omega, unary_succ]

section
variable {L : Type} {P : Program Reg L} {q : Flow Reg}

def gate (site : Site P (sweep (branch q))) : Site P digits :=
  site.loopBody.right.left.left.left

private theorem enter_loop (site : Site P (sweep (branch q))) (w : ℕ) :
    Trace P (some site.beginAt) (before [0] w 0) (some (gate site).beginAt)
      (file (w+1) 0) 51 := by
  let u := context [0]
  let ts := pending 1
  let v := bank u (w+1) 49 (49 :: ts) []
  have test := site.repeatStep (Census.peek_ulist_cons samples 49 ts (s := v) rfl)
  have move : Runs (moveRun samples point) v (file (w+1) 0) 50 := by
    refine (moveRun_runs (A := samples) (B := point) (by decide)
      (s := v) (a := 49) (r := ulist ts) rfl).congr ?_ rfl
    rw [show v point = [] from rfl, List.append_nil]
    funext x
    cases x <;> rfl
  rw [before, show pending 0 = 49 :: pending 1 by decide +kernel]
  exact test.append (move.trace site.loopBody.left.placed)

theorem transfer (site : Site P digits) {W j : ℕ} (lt : j < W) :
    Trace P (some site.beginAt) (file W j) (some site.loopBody.beginAt) (middle W j) 1 := by
  apply site.repeatStep
  rw [timesCode, execute, head_bit lt, List.head?_cons, List.tail_cons]
  refine Prod.ext rfl ?_
  funext x
  cases x <;> rfl

theorem write (site : Site P digits) (W j : ℕ) :
    Trace P (some site.loopBody.beginAt) (middle W j) (some site.beginAt) (file W (j+1)) 1 := by
  have run : Runs (put z false) (middle W j) (file W (j+1)) 1 := by
    refine (put_runs z false (middle W j)).congr ?_ rfl
    funext x
    cases x <;> rfl
  exact run.trace site.loopBody.placed

theorem pairs (site : Site P digits) {W j : ℕ} (le : j ≤ W) :
    Trace P (some site.beginAt) (file W 0) (some site.beginAt) (file W j) (2*j) := by
  induction j with
  | zero => exact .refl
  | succ j ih =>
    have tr := (ih (by omega)).append (transfer site (W := W) (j := j) le)
    rw [show 2*(j+1) = 1+(1+2*j) by omega]
    exact tr.append (write site W j)

end

def clock (j : ℕ) := 10774805354764982 + 5441 + 51 + 2*j

theorem native_start :
    clock (1+2^36) = 10774942793723948 ∧ width-(1+2^36) = 2329612274820759 ∧
    clock width = 15434167343365466 := by decide +kernel

variable (q : Flow Reg)

def pc := Sum.elim (nested (evaluation q)) (fun _ : Unit => (evaluation q).next)
def testPC := pc q (gate (loopSite q)).beginAt
def pushPC := pc q (gate (loopSite q)).loopBody.beginAt

/-- A cut on the test, even when the source has just become empty. -/
theorem at_test {j : ℕ} (le : j ≤ width) :
    Trace (program q) (some .header) (store (Replay.initial Private [false]))
      (some (testPC q)) (wire.embed seed (file width j)) (clock j) := by
  have start := reach (evaluation q) [0] seed (grid_exit q)
  have first := (reader q [0] pad).append (enter_loop (loopSite q) pad)
  have part := first.append (pairs (gate (loopSite q)) le)
  have path := trace_mount_aux (inside (evaluation q)) seed part rfl
  rw [show clock j = (2*j+(51+5441))+10774805354764982 by unfold clock; omega]
  exact start.append path

/-- The intervening cut has a transferred mark and one fewer zero. -/
theorem at_push {j : ℕ} (lt : j < width) :
    Trace (program q) (some .header) (store (Replay.initial Private [false]))
      (some (pushPC q)) (wire.embed seed (middle width j)) (clock j+1) := by
  have path := trace_mount_aux (inside (evaluation q)) seed
    (transfer (gate (loopSite q)) lt) rfl
  rw [Nat.add_comm (clock j) 1]
  exact (at_test q lt.le).append path

private theorem placed_digit (l : digits.Lbl) :
    let d := gate (loopSite q)
    program q (pc q (d.addr l)) = (digits.code d.addr d.next l).mount wire.map (pc q) := by
  intro d
  have live : ∃ x : (stage q).Lbl, d.addr l = .inl x := ⟨_,rfl⟩
  obtain ⟨x,h⟩ := live
  have localCode := d.placed l
  rw [h] at localCode ⊢
  change asRoutine (stage q) x = _ at localCode
  have lift := inside (evaluation q) x
  rw [localCode] at lift
  exact lift

theorem words {j : ℕ} (lt : j < width) :
    stamp (program q (testPC q)) (wire.embed seed (file width j)) = 39 ∧
    stamp (program q (pushPC q)) (wire.embed seed (middle width j)) = 8 := by
  constructor
  · change stamp (program q (pc q ((gate (loopSite q)).addr (.inl ())))) _ = _
    rw [placed_digit q (.inl ())]
    simp only [digits, Flow.code, timesCode, Code.mount, stamp, actions,
      Rename.embed_map, head_bit lt]
    rfl
  · change stamp (program q (pc q ((gate (loopSite q)).addr (.inr ())))) _ = _
    rw [placed_digit q (.inr ())]
    rfl

/-- Both actions occur in order in the same header-to-halt log. -/
theorem consecutive {j : ℕ} (lt : j < width) :
    ((logbook q).map (edgeStamp (program q)))[clock j]? = some 39 ∧
    ((logbook q).map (edgeStamp (program q)))[clock j+1]? = some 8 := by
  have links := (transcript_spec (empty_trace q)).1
  obtain ⟨_,first,_⟩ := links.at_trace (at_test q lt.le) (by simp)
  obtain ⟨_,second,_⟩ := links.at_trace (at_push q lt) (by simp)
  unfold logbook
  constructor
  · rw [List.getElem?_map, first]
    exact congrArg some (words q lt).1
  · rw [List.getElem?_map, second]
    exact congrArg some (words q lt).2

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Dispatch.Sweep.Zero

namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Dispatch
open Probes
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

/-- Predictions for sample eight. Only complete native logs count as observations. -/
theorem sample_eight :
    physical 33 = [2,56,990145178718623,120867331368,560,8607] ∧
    physical 34 = [1,56,1572565427292996,191963553096,1288,836] ∧
    physical 35 = [0,56,2154985675867369,263059774880,168,7401] ∧
    Sweep.Zero.clock width < lo 15 ∧
    (batch ++ laterBatch ++ [33,34,35]).Pairwise (fun p q => hi p < lo q) := by
  decide +kernel

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Dispatch
