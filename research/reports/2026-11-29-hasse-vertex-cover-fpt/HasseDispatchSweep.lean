import HasseDispatchChain
import HasseEmptyKernel
import HasseFlowHistory

/-! Eliminate the inter-call trace assumptions for a placed sweep.
Use the actual preparation code, including the empty-core test, and
return both words to the table before entering the next iteration. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Dispatch.Sweep
open Arith Reg Odometer PointEval
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

def branch (q : Flow Reg) := Flow.test (emptyCode core) emptySolve q
def wires := SampleSweep.alu.rename (by decide)
def context (xs : List ℕ) : Context := ⟨0,0,xs⟩

def pending (k : ℕ) := ((List.range (49-k)).map (· + 1)).reverse
def written (w : ℕ) : ℕ → List Bool
  | 0 => []
  | k+1 => record (w+1) (fun _ => 1) (49-k) ++ written w k

def before (xs : List ℕ) (w k : ℕ) := bank (context xs) (w+1) 49 (pending k) (written w k)

def saved (xs : List ℕ) (w k : ℕ) :=
  (bank (context xs) (w+1) 49 (pending (k+1)) (written w k))[z ↦ enc (w+1) (49-k : ℕ)]

variable {L : Type} {P : Program Reg L} {q : Flow Reg}

def division (site : Site P (sweep (branch q))) : Site P (divFlow SampleSweep.alu) :=
  site.loopBody.right.right.left.yes.right.left

private theorem prep (site : Site P (sweep (branch q))) (u : Context) (zero : u.n = 0)
    (empty : u.h = 0) (w t : ℕ) (ts : List ℕ) (buf : List Bool) :
    let v := bank u (w+1) 49 ts buf
    Trace P (some site.beginAt) (bank u (w+1) 49 (t::ts) buf)
      (some (division site).beginAt) (wires.embed (v[z ↦ enc (w+1) t]) (input w))
      (preparation (w+1) t) := by
  intro v
  have test := site.repeatStep (Census.peek_ulist_cons samples t ts
    (s := bank u (w+1) 49 (t::ts) buf) rfl)
  have h1 : Runs (moveRun samples point) (bank u (w+1) 49 (t::ts) buf)
      (v[point ↦ unary t]) (t+1) := by
    refine (moveRun_runs (A := samples) (B := point) (by decide)
      (s := bank u (w+1) 49 (t::ts) buf) (a := t) (r := ulist ts) rfl).congr ?_ rfl
    rw [show bank u (w+1) 49 (t::ts) buf point = List.nil from rfl,List.append_nil]
    funext A
    cases A <;> rfl
  have h2 := natWordFlow_runs SampleSweep.alu (W := pw) (W' := base) (N := point) (N' := save)
    (One := one) (C := z) (T := tmp) (T' := aux) (by decide) w t (s := v[point ↦ unary t])
    rfl rfl rfl rfl rfl rfl (by
      intro A hA
      simp [Wiring.list,SampleSweep.alu] at hA
      rcases hA with h|h|h|h|h|h|h <;> subst A <;> rfl) rfl rfl
  let r := v[z ↦ enc (w+1) t]
  have readyCode : Runs (natWordFlow SampleSweep.alu pw base point save one z tmp aux)
      (v[point ↦ unary t]) (r[point ↦ unary t])
      (t*(9*(w+1)+10)+t+7*w+16) :=
    h2.congr (by funext x; cases x <;> rfl) rfl
  have select := site.loopBody.right.right.left.takeYes
    (Layout.emptyCode_unary (A := core) (n := 0) (s := r[point ↦ unary t])
      (by change unary u.h = _; rw [empty]))
  have assembly := buildTwo_exact w 0 t r rfl (by change unary u.n = _; rw [zero])
    rfl rfl (fun _ => rfl)
  have words : Runs buildTwo (r[point ↦ unary t]) (wires.embed r (input w))
      (Two.assembleCost w 0 t) :=
    assembly.congr (by funext x; cases x <;> rfl) rfl
  have a1 := test.append (h1.trace site.loopBody.left.placed)
  have a2 := a1.append (readyCode.trace site.loopBody.right.left.placed)
  have a3 := a2.append select
  have a4 := a3.append (words.trace site.loopBody.right.right.left.yes.left.placed)
  have cost : Two.assembleCost w 0 t + (1+(t*(9*(w+1)+10)+t+7*w+16+(t+1+1))) =
      preparation (w+1) t := by
    unfold Two.assembleCost Two.prepCost preparation
    ring
  rw [cost] at a4
  exact a4

theorem enter (site : Site P (sweep (branch q))) (xs : List ℕ) (w k : ℕ) (valid : k < 49) :
    Trace P (some site.beginAt) (before xs w k) (some (division site).beginAt)
      (wires.embed (saved xs w k) (input w)) (preparation (w+1) (49-k)) := by
  have eq : pending k = (49-k) :: pending (k+1) := by
    unfold pending
    rw [show 49-k = 49-(k+1)+1 by omega,List.range_succ,List.map_append,List.reverse_append]
    rfl
  rw [before,eq]
  exact prep site (context xs) rfl rfl w (49-k) _ _

theorem store_record (site : Site P (sweep (branch q))) (xs : List ℕ) (w k : ℕ) :
    Trace P (some (division site).next) (wires.embed (saved xs w k) (output w))
      (some site.beginAt) (before xs w (k+1)) (6*((w+1)+1)) := by
  let r := saved xs w k
  let y := enc (w+1) 1
  let u := wires.embed r (output w)
  have h1 := moveWord_runs (A := c) (B := total) (T := tmp) (by decide)
    y (s := u) rfl rfl
  have h2 := moveWord_runs (A := total) (B := tab) (T := tmp) (by decide)
    y (s := r[total ↦ y]) rfl rfl
  have h3 := moveWord_runs (A := z) (B := tab) (T := tmp) (by decide)
    (enc (w+1) (49-k : ℕ)) (s := r[total ↦ List.nil][tab ↦ y ++ written w k]) rfl rfl
  have move : Runs (moveWord c total tmp) u (r[total ↦ y]) (2*(w+1)+2) := by
    refine h1.congr ?_ (by simp only [y,enc_length])
    rw [show u total = List.nil from rfl,List.append_nil]
    funext x
    cases x <;> rfl
  have writeOne : Runs (moveWord total tab tmp) (r[total ↦ y])
      (r[total ↦ List.nil][tab ↦ y ++ written w k]) (2*y.length+2) :=
    h2.congr (by funext x; cases x <;> rfl) rfl
  have write := (writeOne.seq h3).trace site.loopBody.right.right.right.placed
  have path := (move.trace site.loopBody.right.right.left.yes.right.right.placed).append write
  have eq : (r[total ↦ List.nil][tab ↦ y ++ written w k])[z ↦ List.nil]
      [tab ↦ enc (w+1) (49-k : ℕ) ++ (y ++ written w k)] = before xs w (k+1) := by
    simp only [before,written,record,List.append_assoc]
    funext x
    cases x <;> rfl
  rw [← eq]
  simp only [y,enc_length] at path
  rw [show 6*((w+1)+1) = 2*(w+1)+2+(2*(w+1)+2)+(2*(w+1)+2) by omega]
  exact path

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Dispatch.Sweep
