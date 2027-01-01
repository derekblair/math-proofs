import HasseRecursiveClock
import HasseIndependentRoots

/-! Replace the observer of a complete recursive solve by a recurrence.
At every retained point the time is reconstructed with empty histories.
The original machine continues to pay the full time for every sample. -/
namespace HasseCounting.Stack.SampleSweep
open Reg Arith Routines Grid CoMoMRecursiveEvaluator CoMoMGenericMinors HasseVertexCoverFPT
local notation:max v "[" k " ↦ " t "]" => Function.update v k t
set_option maxRecDepth 7000
set_option maxHeartbeats 6000000

/-- Four moves of the active word and two changes to the dimension. -/
theorem routedRoot_exact {r W n : ℕ} {s t : Store Reg} {positive : Flow Reg}
    (p : Alphabet (r+1) → ℤ) (hs : ActiveReady s W p) (ht : ActiveReady t W p)
    (run : Runs (childRoute positive) (full s) (full t) n) :
    Runs (withActive (routed positive)) s t (16*W+14+n) := by
  have moves (v : Store Reg) (h : ActiveReady v W p) :
      Runs (popWord pw tmp (work 0) (work 20) aux) v (suspended v W p) (4*W+3) ∧
      Runs (popWord pw tmp (work 20) (work 0) aux) (suspended v W p) v (4*W+3) := by
    refine ⟨Child.suspend (I := pw) (J := tmp) (A := work 20) (P := work 0) (T := aux)
      (by decide) W r p h.target h.width h.temp h.scratch,?_⟩
    have back := Child.resume (I := pw) (J := tmp) (A := work 20) (P := work 0) (T := aux)
      (by decide) W r p (v (work 20)) (s := suspended v W p) rfl rfl h.width h.temp h.scratch
    refine back.congr ?_ rfl
    funext x
    by_cases hx : x = work 0
    · subst x; exact h.target.symm
    by_cases hy : x = work 20
    · subst x; rfl
    simp [suspended,hx,hy]
  obtain ⟨a,b⟩ := moves s hs
  obtain ⟨c,d⟩ := moves t ht
  have last := drop_runs (work 11) (full t)
  simp only [full,Function.update_self,List.tail_cons,Function.update_idem,Function.update_eq_self] at last
  have middle := b.seq ((put_runs (work 11) true s).seq (run.seq (last.seq c)))
  exact (a.seq (middle.seq d)).congr rfl (by omega)

namespace Segment

noncomputable def recursiveTicks (I : Input) (j t : ℕ) (rest : List ℕ) (out : List Bool) :=
  let M := HasseFixedCoreCount.bound (Points.order I j)
  let w := width I - 1
  let fuel := pairedRecords.tables.budget.time I
  let V := Clock.visit M w fuel (types (Points.order I j).length)
    (perturb (Points.roundD I j) (Points.roundB I j) t) (fun _ => 1)
    (Points.roundP I j) (marked (full (countedRoot I j t rest out)))
  16*width I+14+(1+V true+2)

/-- All three descents use the same invariant. The width, matrix,
targets, initial stores and fuel come from the retained point. -/
theorem rootFlow_exact (I : Input) (j : ℕ) (hj : j < Loop.rounds I)
    (hv : Loop.valid I j = true) (ho : Points.order I j ≠ List.nil)
    (t : ℕ) (ht : t ∈ Reader.retained I) (rest : List ℕ) (out : List Bool) :
    let s := countedRoot I j t rest out
    Runs rootFlow s (s[total ↦ enc (width I) (numerator I j t)]) (recursiveTicks I j t rest out) := by
  intro s
  let w := width I - 1
  let fuel := pairedRecords.tables.budget.time I
  have plan := Clock.visit_plan (seed := BankSeed I j t rest out) (w := w) (limit := fuel)
    (by unfold HasseFixedCoreCount.bound; omega)
    (by
      intro d A l q v seeded
      cases seeded
      exact rootBankFrame I j t rest out)
    (fun _ _ _ _ _ reach pos => pairedFinish_exact I j hj hv ho t ht rest out reach pos)
    _ _ _ _ _ (.root .start)
  have layout := rootBankFrame I j t rest out
  have h := layout.call
  have ready : CallReady (full s) w (Points.roundP I j) :=
    ⟨h.target,h.count,h.width,h.temp,h.scratch,h.left,h.out,h.saved,h.result⟩
  have call := Clock.root_exact ready layout.range plan rfl
  let u := s[total ↦ enc (width I) (numerator I j t)]
  have eq : answerWord (full s) w (numerator I j t) = full u := by
    have hi : Points.interpWidth I.n ≤ width I := Reader.width_output _ _
    unfold Points.interpWidth at hi
    have hw : width I = w+1 := by unfold w; omega
    unfold answerWord full u
    rw [← hw]
    funext i
    by_cases h : i = total
    · subst i; rfl
    simp [Function.update_apply,h]
  have start := rootReady I j t rest out
  exact routedRoot_exact (positive := pairedRecursive) (rootTarget I j) start (t := u)
    ⟨start.target,start.width,start.temp,start.scratch⟩ (call.congr eq rfl)

/-- The recursive formula agrees with a literal observation even
when the stacks contain other pending points and earlier records. -/
theorem oneRoot_recursive (I : Input) (d : Cut) (t : ℕ) (ok : AtRoot I d t)
    (rest : List ℕ) (out : List Bool) :
    (oneRoot I d t ok).1 = recursiveTicks I d.index t rest out := by
  have ht := ok.2.2
  rw [nodes,Reader.tableNodes_eq] at ht
  have ho : Points.order I d.index ≠ [] := by
    intro e
    have len : (Points.order I d.index).length = (Exec.core I).length := Points.pick_length I d.index
    rw [e,List.length_nil] at len
    exact (Nat.ne_of_gt ok.2.1) len.symm
  have run := rootFlow_exact I d.index ok.1.1 ok.1.2 ho t ht rest out
  have seen := (doubling_spec (root_reaches I d t ok rest out)
    (Replay.flowTrial_cutoff run (rootCells_eq I d t rest out))).1
  rw [← measureRoot_eq I d t ok rest out]
  simp only [measureRoot,dite_eq_left ok,seen]

noncomputable def recursiveOrder (I : Input) (d : Cut) :=
  ((nodes I).reverse.map fun t => recursiveTicks I d.index t List.nil List.nil).sum

theorem perOrder_recursive (I : Input) (d : Cut) (valid : Valid I d)
    (pos : 0 < (Exec.core I).length) : perOrder I d = recursiveOrder I d := by
  have log (ts : List ℕ) (ok : ∀ t ∈ ts, AtRoot I d t) :
      independentTimes I d ts ok = ts.map fun t => recursiveTicks I d.index t List.nil List.nil := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      rw [independentTimes,List.map_cons,oneRoot_recursive I d t (ok t List.mem_cons_self) List.nil List.nil]
      exact congrArg (List.cons _) (ih (fun u hu => ok u (List.mem_cons_of_mem _ hu)))
  rw [perOrder,dite_eq_left (And.intro valid pos),recursiveOrder]
  exact congrArg List.sum (log (nodes I).reverse
    (fun _ ht => ⟨valid,pos,List.mem_reverse.mp ht⟩))

/-- For both proper-core programs the full recursive term in the
halt formula now uses only the local observations of positive frames. -/
theorem recursive_times (I : Input) (pos : 0 < (Exec.core I).length)
    (lt : (Exec.core I).length < I.n) :
    let w := (automatic I).result
    (pairedLiteral I).result.last = outside w.last w.cuts +
        (w.cuts.map (recursiveOrder I)).sum +
        (Exec.candidates I).card * sharedTicks (Exec.core I).length I.n ∧
    (adaptiveLiteral I).result.last =
      (pairedLiteral I).result.last + (Exec.candidates I).card * offset I := by
  apply literal_times_common I pos lt (recursiveOrder I) (sharedTicks (Exec.core I).length I.n)
  intro d valid
  dsimp only
  rw [← perOrder_recursive I d valid pos]
  exact independent_clock I pos d valid

end Segment
end HasseCounting.Stack.SampleSweep
