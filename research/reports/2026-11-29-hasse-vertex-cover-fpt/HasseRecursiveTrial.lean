import HasseRootRecurrence
import HasseClockCutoff

/-! Executable root measurements from the input. Use the same fuel for
each local observation and test the reconstructed duration at the end.
The operand bound enters the termination proof only. -/
namespace HasseCounting.Stack.SampleSweep
open HasseVertexCoverFPT CoMoMRecursiveEvaluator CoMoMActualStep CoMoMGenericMinors
set_option maxRecDepth 7000
set_option maxHeartbeats 6000000

namespace Clock

/-- A packed target lists the active coordinate first. Both the
table and the population use the original column numbering. -/
def frameTime {M : ℕ} (h w t r fuel : ℕ) (m : Fin M → ℕ) (targets : List ℤ) (s : Store Reg) :=
  let p := fun i : Alphabet r => targets.reverse.getD (Exec.number r i).val 0
  let D := fun (k : Fin M) (i : Alphabet r) => (sampleEntry h t k.val (Exec.number r i).val : ℚ)
  1 + visit M w fuel r D m p (marked s) true + 2

def capped (fuel price : ℕ) := if price ≤ fuel then some price else none

private theorem frame_agree (I : Input) (j : ℕ) (hj : j < Loop.rounds I)
    (hv : Loop.valid I j = true) (ho : Points.order I j ≠ List.nil)
    (t : ℕ) (ht : t ∈ Reader.retained I) (fuel : ℕ) :
    let h := (Exec.core I).length
    let r := types (Points.order I j).length
    let w := width I - 1
    let m := fun _ : Slot (Points.order I j) => 1
    let s := full (countedRoot I j t [] [])
    let xs := ((Loop.roundCensus I j).map (fun x : ℕ => (x : ℤ))).reverse
    let limit := pairedRecords.tables.cells.operands.budget.time I
    Agree fuel (frameTime h w t r fuel m xs s)
      (1 + visit _ w limit r (perturb (Points.roundD I j) (Points.roundB I j) t)
        m (Points.roundP I j) (marked s) true + 2) := by
  intro h r w m s xs limit
  have data := sampleData_of_reach I j t [] [] (.root .start)
  have mat : (fun (k : Slot (Points.order I j)) (i : Alphabet r) =>
      (sampleEntry h t k.val (Exec.number r i).val : ℚ)) =
      perturb (Points.roundD I j) (Points.roundB I j) t := by
    funext k i
    exact (data.columns k i).symm
  have pop : (fun i : Alphabet r => xs.reverse.getD (Exec.number r i).val 0) =
      Points.roundP I j := by
    funext i
    have eq : xs = Child.rows r (Points.roundP I j) := census_rows I j
    rw [eq,List.getD_eq_getElem _ _ (by
      rw [List.length_reverse,Child.rows_length]
      exact (Exec.number r i).isLt)]
    exact rows_number _ _ i
  dsimp only [frameTime]
  rw [mat,pop]
  refine (Agree.same.add (visit_agree (seed := BankSeed I j t [] []) ?_
    r _ _ _ _ (.root .start) true)).add Agree.same
  intro a D b p v reach pos
  have col := sampleData_of_reach I j t [] [] reach
  let l := (p (active (Alphabet a))).toNat - 1
  have hp : p (active (Alphabet a)) = ↑(l+1 : ℕ) := by unfold l; omega
  let d := fun (k : Slot (Points.order I j)) (i : Alphabet a) =>
    sampleEntry h t k.val (Exec.number a i).val
  let z := fun (k : Slot (Points.order I j)) => sampleEntry h t k.val a
  have hd : ∀ k i, D k (.inl i) = d k i := fun k i => col.columns k (.inl i)
  have hz : ∀ k, D k (active (Alphabet a)) = z k := fun k => col.columns k (active (Alphabet a))
  obtain ⟨cells,_⟩ := pairedRecords.tables.cells.operands.run I j hj hv ho t ht [] []
    a D b p v reach l hp d z hd hz
  exact finish_agree (d := Dot.ticks (width I - 1) (v Reg.core).length a b) cells

end Clock

namespace Segment

def recursiveTrial (I : Input) (d : Cut) (t fuel : ℕ) : Option ℕ :=
  let h := (Exec.core I).length
  let W := Reader.pairWidth h I.n
  let m := fun _ : Slot (Points.order I d.index) => 1
  let xs := ((Loop.roundCensus I d.index).map (fun x : ℕ => (x : ℤ))).reverse
  let s := full (Replay.store (rootCells I d t [] []))
  Clock.capped fuel (16*W+14+
    Clock.frameTime h (W-1) t (types (Points.order I d.index).length) fuel m xs s)

/-- A trial succeeds exactly at the duration of the standalone root,
even if a smaller trial exhausted its fuel inside a nested assembler. -/
theorem recursiveTrial_cutoff (I : Input) (d : Cut) (t : ℕ) (ok : AtRoot I d t) (fuel : ℕ) :
    recursiveTrial I d t fuel =
      if (oneRoot I d t ok).1 ≤ fuel then some (oneRoot I d t ok).1 else none := by
  have ht := ok.2.2
  rw [nodes,Reader.tableNodes_eq] at ht
  have ho : Points.order I d.index ≠ [] := by
    intro e
    have len : (Points.order I d.index).length = (Exec.core I).length := Points.pick_length I d.index
    rw [e,List.length_nil] at len
    exact (Nat.ne_of_gt ok.2.1) len.symm
  have h := Clock.frame_agree I d.index ok.1.1 ok.1.2 ho t ht fuel
  rw [oneRoot_recursive I d t ok [] []]
  dsimp only [recursiveTrial]
  rw [rootCells_eq]
  exact ((Clock.Agree.same (x := 16*width I+14)).add h).cutoff

def timedRoot (I : Input) (d : Cut) (t : ℕ) (ok : AtRoot I d t) :=
  doubling (recursiveTrial I d t) (reaches_of_cutoff (recursiveTrial_cutoff I d t ok))

theorem timedRoot_spec (I : Input) (d : Cut) (t : ℕ) (ok : AtRoot I d t) :
    (timedRoot I d t ok).result = (oneRoot I d t ok).1 ∧
      FirstBudget (timedRoot I d t ok) (oneRoot I d t ok).1 :=
  doubling_spec (reaches_of_cutoff (recursiveTrial_cutoff I d t ok)) (recursiveTrial_cutoff I d t ok)

def timedLog (I : Input) (d : Cut) :
    (ts : List ℕ) → (∀ t ∈ ts, AtRoot I d t) → List ℕ
  | [], _ => []
  | t :: ts, ok => (timedRoot I d t (ok t List.mem_cons_self)).result ::
      timedLog I d ts (fun u hu => ok u (List.mem_cons_of_mem _ hu))

def timedOrder (I : Input) (d : Cut) :=
  if h : Valid I d ∧ 0 < (Exec.core I).length then
    (timedLog I d (nodes I).reverse (fun _ ht => ⟨h.1,h.2,List.mem_reverse.mp ht⟩)).sum
  else 0

theorem timedOrder_eq (I : Input) (d : Cut) : timedOrder I d = perOrder I d := by
  have log (ts : List ℕ) (ok : ∀ t ∈ ts, AtRoot I d t) :
      timedLog I d ts ok = independentTimes I d ts ok := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      rw [timedLog,independentTimes,(timedRoot_spec I d t (ok t List.mem_cons_self)).1]
      exact congrArg (List.cons _) (ih (fun u hu => ok u (List.mem_cons_of_mem _ hu)))
  by_cases h : Valid I d ∧ 0 < (Exec.core I).length
  · simp only [timedOrder,perOrder,dif_pos h]
    exact congrArg List.sum (log (nodes I).reverse (fun _ ht => ⟨h.1,h.2,List.mem_reverse.mp ht⟩))
  · simp only [timedOrder,perOrder,dif_neg h]

/-- The recursive part is executable without supplying any duration,
solved bank, witness, or bound on an operand flow. -/
theorem timed_times (I : Input) (pos : 0 < (Exec.core I).length)
    (lt : (Exec.core I).length < I.n) :
    let w := (automatic I).result
    (pairedLiteral I).result.last = outside w.last w.cuts +
        (w.cuts.map (timedOrder I)).sum +
        (Exec.candidates I).card * sharedTicks (Exec.core I).length I.n ∧
    (adaptiveLiteral I).result.last =
      (pairedLiteral I).result.last + (Exec.candidates I).card * offset I := by
  rw [show timedOrder I = perOrder I from funext (timedOrder_eq I)]
  exact independent_times I pos lt

end Segment
end HasseCounting.Stack.SampleSweep
