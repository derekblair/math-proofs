import HasseDispatchZero

/-! From the last test of the first zeroWord to the first true push
of oneWord. Both restores return the unary width. The second word
starts empty and loses its low zero just before the push. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Dispatch.Sweep.Restore
open Reg Replay Replay.Actions
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

section
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

def tapes (W p b a : ℕ) : Store Reg :=
  (bank (context [0]) p 49 (pending 1) List.nil)[point ↦ unary 49]
    [base ↦ unary b][z ↦ List.replicate W false][one ↦ List.replicate a false]

end

def back (W a j : ℕ) := tapes W j (W-j) a
def growing (W j : ℕ) := tapes W (W-j) j j
def writing (W j : ℕ) := tapes W (W-(j+1)) (j+1) j
def fill : Flow Reg := .loop (timesCode pw base) (put one false)

private theorem end_zero (W : ℕ) : Runs Zero.digits (Zero.file W W) (back W 0 0) 1 := by
  have empty : Zero.file W W pw = [] := by
    change unary (W-W) = []
    rw [Nat.sub_self, unary_zero]
  apply Runs.exit
  rw [timesCode, execute, empty]
  refine Prod.ext rfl ?_
  funext x
  cases x <;> rfl

private theorem end_fill (W : ℕ) : Runs fill (growing W W) (back W W 0) 1 := by
  have empty : growing W W pw = [] := by
    change unary (W-W) = []
    rw [Nat.sub_self, unary_zero]
  apply Runs.exit
  rw [timesCode, execute, empty]
  refine Prod.ext rfl ?_
  funext x
  cases x <;> rfl

private theorem end_back (W a : ℕ) :
    Runs (moveAll base pw) (back W a W) (tapes W W 0 a) 1 := by
  have empty : back W a W base = [] := by
    change unary (W-W) = []
    rw [Nat.sub_self, unary_zero]
  apply Runs.exit
  rw [allCode, execute, empty]
  refine Prod.ext rfl ?_
  funext x
  cases x <;> rfl

section
variable {L : Type} {P : Program Reg L} {W j : ℕ}

private theorem restores (d : Site P (moveAll base pw)) (a : ℕ) (le : j ≤ W) :
    Trace P (some d.beginAt) (back W a 0) (some d.beginAt) (back W a j) j := by
  induction j with
  | zero => exact .refl
  | succ j ih =>
    have top : back W a j base = true :: unary (W-(j+1)) := by
      change unary (W-j) = _
      rw [show W-j = W-(j+1)+1 by omega, unary_succ]
    have step : Trace P (some d.beginAt) (back W a j) (some d.beginAt) (back W a (j+1)) 1 := by
      apply d.repeatStep
      rw [allCode, execute, top, List.head?_cons, List.tail_cons]
      refine Prod.ext rfl ?_
      funext x
      cases x <;> rfl
    have path := (ih (by omega)).append step
    rw [Nat.add_comm 1 j] at path
    exact path

private theorem send (d : Site P fill) (lt : j < W) :
    Trace P (some d.beginAt) (growing W j) (some d.loopBody.beginAt) (writing W j) 1 := by
  have top : growing W j pw = true :: unary (W-(j+1)) := by
    change unary (W-j) = _
    rw [show W-j = W-(j+1)+1 by omega, unary_succ]
  apply d.repeatStep
  rw [timesCode, execute, top, List.head?_cons, List.tail_cons]
  refine Prod.ext rfl ?_
  funext x
  cases x <;> rfl

private theorem pairs (d : Site P fill) (le : j ≤ W) :
    Trace P (some d.beginAt) (growing W 0) (some d.beginAt) (growing W j) (2*j) := by
  induction j with
  | zero => exact .refl
  | succ j ih =>
    have putBit : Runs (put one false) (writing W j) (growing W (j+1)) 1 := by
      refine (put_runs one false (writing W j)).congr ?_ rfl
      funext x
      cases x <;> rfl
    have path := (ih (by omega)).append (send d (j := j) (W := W) le)
    rw [show 2*(j+1) = 1+(1+2*j) by omega]
    exact path.append (putBit.trace d.loopBody.placed)

end

def firstClock (j : ℕ) := Zero.clock width + 1 + j
def secondClock (j : ℕ) := firstClock width + 1 + 2*j
def lastClock (j : ℕ) := secondClock width + 1 + j
def popClock := lastClock width + 1

theorem cuts :
    firstClock 0 = 15434167343365467 ∧ firstClock width = 17763848337662963 ∧
    secondClock 0 = 17763848337662964 ∧ secondClock width = 22423210326257956 ∧
    lastClock 0 = 22423210326257957 ∧ lastClock width = 24752891320555453 ∧
    popClock+1 = 24752891320555455 := by decide +kernel

abbrev Local (q : Flow Reg) := (asRoutine (stage q)).prog

abbrev Visit (q : Flow Reg) (i : (stage q).Lbl ⊕ Unit) (s : Store Reg) (n : ℕ) :=
  Trace (program q) (some .header) (store (Replay.initial Private [false]))
    (some (Zero.pc q i)) (wire.embed seed s) n

private theorem extend {q : Flow Reg} {i k : (stage q).Lbl ⊕ Unit} {s t : Store Reg} {n m : ℕ}
    (hit : Visit q i s n) (path : Trace (Local q) (some i) s (some k) t m) :
    Visit q k t (n+m) := by
  rw [Nat.add_comm n m]
  exact hit.append (trace_mount_aux (inside (evaluation q)) seed path rfl)

variable (q : Flow Reg)

def firstBack : Site (Local q) (moveAll base pw) :=
  (loopSite q).loopBody.right.left.left.right

def second : Site (Local q) fill :=
  (loopSite q).loopBody.right.left.right.left.left.left

def lastBack : Site (Local q) (moveAll base pw) :=
  (loopSite q).loopBody.right.left.right.left.left.right

def popOne : Site (Local q) (drop one) :=
  (loopSite q).loopBody.right.left.right.left.right.left

def markOne : Site (Local q) (put one true) :=
  (loopSite q).loopBody.right.left.right.left.right.right

theorem at_first {j : ℕ} (le : j ≤ width) :
    Visit q (firstBack q).beginAt (back width 0 j) (firstClock j) := by
  have start : Visit q (Zero.gate (loopSite q)).beginAt (Zero.file width width)
      (Zero.clock width) := Zero.at_test q le_rfl
  have go := extend start ((end_zero width).trace (Zero.gate (loopSite q)).placed)
  exact extend go (restores (firstBack q) 0 le)

theorem at_second {j : ℕ} (le : j ≤ width) :
    Visit q (second q).beginAt (growing width j) (secondClock j) := by
  have go := extend (at_first q le_rfl) ((end_back width 0).trace (firstBack q).placed)
  exact extend go (pairs (second q) le)

theorem at_push {j : ℕ} (lt : j < width) :
    Visit q (second q).loopBody.beginAt (writing width j) (secondClock j+1) :=
  extend (at_second q lt.le) (send (second q) lt)

theorem at_last {j : ℕ} (le : j ≤ width) :
    Visit q (lastBack q).beginAt (back width width j) (lastClock j) := by
  have go := extend (at_second q le_rfl) ((end_fill width).trace (second q).placed)
  exact extend go (restores (lastBack q) width le)

theorem at_pop :
    Visit q (popOne q).beginAt (tapes width width 0 width) popClock :=
  extend (at_last q le_rfl) ((end_back width width).trace (lastBack q).placed)

/-- The next instruction will write the only true bit of oneWord. -/
theorem at_right :
    Visit q (markOne q).beginAt (tapes width width 0 pad) 24752891320555455 := by
  have run : Runs (drop one) (tapes width width 0 width) (tapes width width 0 pad) 1 := by
    refine (drop_runs one _).congr ?_ rfl
    funext x
    cases x <;> rfl
  exact extend (at_pop q) (run.trace (popOne q).placed)

def action (n : ℕ) := ((logbook q).map (edgeStamp (program q)))[n]?

private theorem observed {p : Flow Reg} (d : Site (Local q) p) (l : p.Lbl)
    {v : Store Reg} {n : ℕ} (hit : Visit q (d.addr l) v n)
    (live : ∃ x : (stage q).Lbl, d.addr l = .inl x) :
    action q n = some (stamp ((p.code d.addr d.next l).mount wire.map (Zero.pc q))
      (wire.embed seed v)) := by
  have code : program q (Zero.pc q (d.addr l)) =
      (p.code d.addr d.next l).mount wire.map (Zero.pc q) := by
    obtain ⟨x,h⟩ := live
    have localCode := d.placed l
    rw [h] at localCode ⊢
    change asRoutine (stage q) x = _ at localCode
    have lift := inside (evaluation q) x
    rw [localCode] at lift
    exact lift
  have links := (transcript_spec (empty_trace q)).1
  obtain ⟨_,pos,_⟩ := links.at_trace hit (by simp)
  unfold action logbook
  rw [List.getElem?_map, pos]
  change some (stamp (program q (Zero.pc q (d.addr l))) (wire.embed seed v)) = _
  rw [code]

private theorem restore_word (d : Site (Local q) (moveAll base pw)) (a j : ℕ)
    {n : ℕ} (hit : Visit q d.beginAt (back width a j) n)
    (live : ∃ x : (stage q).Lbl, d.addr (.inl ()) = .inl x) :
    action q n = some (if width-j = 0 then 5 else 39) := by
  rw [observed q d (.inl ()) hit live]
  have src : back width a j base = unary (width-j) := rfl
  simp only [moveAll, Flow.code, allCode, Code.mount, stamp, actions, Rename.embed_map, src]
  cases width-j <;> rfl

theorem restore_words {j : ℕ} (le : j ≤ width) :
    action q (firstClock j) = some (if width-j = 0 then 5 else 39) ∧
    action q (lastClock j) = some (if width-j = 0 then 5 else 39) :=
  ⟨restore_word q (firstBack q) 0 j (at_first q le) ⟨_,rfl⟩,
   restore_word q (lastBack q) width j (at_last q le) ⟨_,rfl⟩⟩

theorem pair_words {j : ℕ} (lt : j < width) :
    action q (secondClock j) = some 39 ∧ action q (secondClock j+1) = some 8 := by
  constructor
  · rw [observed q (second q) (.inl ()) (at_second q lt.le) ⟨_,rfl⟩]
    have top : growing width j pw = true :: unary (width-(j+1)) := by
      change unary (width-j) = _
      rw [show width-j = width-(j+1)+1 by omega, unary_succ]
    simp only [fill, Flow.code, timesCode, Code.mount, stamp, actions, Rename.embed_map, top]
    rfl
  · rw [observed q (second q) (.inr ()) (at_push q lt) ⟨_,rfl⟩]
    rfl

theorem boundaries :
    action q (Zero.clock width) = some 5 ∧ action q (secondClock width) = some 5 ∧
    action q popClock = some 6 ∧ action q 24752891320555455 = some 9 := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [observed q (Zero.gate (loopSite q)) (.inl ()) (Zero.at_test q le_rfl) ⟨_,rfl⟩]
    rfl
  · rw [observed q (second q) (.inl ()) (at_second q le_rfl) ⟨_,rfl⟩]
    rfl
  · rw [observed q (popOne q) () (at_pop q) ⟨_,rfl⟩]
    rfl
  · rw [observed q (markOne q) () (at_right q) ⟨_,rfl⟩]
    rfl

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Dispatch.Sweep.Restore
