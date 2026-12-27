import URMForestProjection
import URMForestReduction

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open Finset
variable {b v m : ℕ} (B T : Finset (Fin v)) (cover : Fin v → Bool) (u : Fin v → ℕ)
    (w : Fin m → Weight) (p : Fin m → Fin v × Fin v) (old : Finset (Fin v))

/-- Only the mask and the pass bit supply data to this continuation.
Use the original full occurrence set for the first projection charge. -/
def finishMask (s : Finset (Fin m))
    (eq : s = accepted p w (fun e => e ∈ (univ : Finset (Fin m)))) (pass : Bool) :=
  let g := (accepted_on p w (fun e => e ∈ (univ : Finset (Fin m)))).toTree univ s
    (fun i => by rw [eq]) (by intro i _; exact ⟨mem_univ _,mem_univ _⟩)
  if pass then
    some (URMForestLift.Reduction.Output.entry B T old univ cover u w (compress w T g (subset_univ _)))
  else none

theorem finishMask_eq (s : Finset (Fin m))
    (eq : s = accepted p w (fun e => e ∈ (univ : Finset (Fin m)))) (pass : Bool)
    (ok : pass = true ↔ ∀ i, (ofLex (w i)).2 = false → i ∈ s) :
    finishMask B T cover u w p old s eq pass =
      URMForestLift.Reduction.Output.runAll B T cover u w p old := by
  subst s
  have gate : pass = true ↔ ∀ i, i ∈ (univ : Finset (Fin m)) → (!(ofLex (w i)).2) = true →
      i ∈ accepted p w (fun e => e ∈ (univ : Finset (Fin m))) := by
    have low (x : Bool) : (!x) = true ↔ x = false := by cases x <;> decide
    rw [ok]
    exact ⟨fun h i _ t => h i ((low _).mp t),fun h i t => h i (mem_univ _) ((low _).mpr t)⟩
  unfold finishMask URMForestLift.Reduction.Output.runAll URMForestLift.Reduction.Output.emit transition
  by_cases h : pass = true
  · rw [if_pos h,if_pos (gate.mp h)] <;> rfl
  · rw [if_neg h,if_neg (mt gate.mpr h)] <;> rfl

/-- Projection sees active terminals. Addresses and rank counters
see the whole bag. All circuits run even on a failed forest test. -/
def signedFinish (b : ℕ) (a : Bus m)
    (eq : readMask a = accepted p w (fun e => e ∈ (univ : Finset (Fin m)))) (pass : Bool)
    (hv : v ≤ 7*b+1) (hm : m ≤ 7*b+1) (hw : ∀ i, (ofLex (w i)).1 ≤ 7*b+1) :
    Output (Option (URMForestLift.Reduction.Output.Entry B.card)) :=
  let f := wiredCompression T p w a eq (hv.trans_lt (capacity b)) (hm.trans_lt (capacity b))
    (fun i => (hw i).trans_lt (capacity b)) pass
  let t := f.value
  let z := projectionBit old T t.edges u w b
  let r := gatherEntry B T t cover u w (hv.trans_lt (capacity b))
    (hm.trans_lt (capacity b)) (polarity z.value)
  ⟨if pass then some r.value else none,f.gates+(z.gates+r.gates)⟩

theorem signedFinish_eq (a : Bus m)
    (eq : readMask a = accepted p w (fun e => e ∈ (univ : Finset (Fin m)))) (pass : Bool)
    (hv : v ≤ 7*b+1) (hm : m ≤ 7*b+1)
    (hu : ∀ x, u x ≤ 7*b+1) (hw : ∀ i, (ofLex (w i)).1 ≤ 7*b+1) :
    signedFinish B T cover u w p old b a eq pass hv hm hw =
      ⟨finishMask B T cover u w p old (readMask a) eq pass,
        compressionPrice v m (depth b) + (projectionPrice b v m +
          (rankPrice v m (depth b) + columnPrice v m (depth b)))⟩ := by
  have charge (H : Finset (Fin m)) := projectionBit_spec old T H u w hu hw
  have entry (t : URMForestLift.Reduction.Tree (Fin m) (Fin v)) (sign : ℤ) :=
    gatherEntry_eq B T t cover u w (hv.trans_lt (capacity b)) (hm.trans_lt (capacity b))
      sign (fun x => (hu x).trans_lt (capacity b)) (fun i => (hw i).trans_lt (capacity b))
  cases pass <;>
    simp only [signedFinish,finishMask,Bool.false_eq_true,if_false,if_true,
      wiredCompression_eq,reducedTree,projectionBit_gates,charge,entry,
      URMForestLift.Reduction.Output.entry]

def emitScan (fit : FitsScan b v w) (hm : m ≤ 7*b+1) :=
  let z := numbered b p w
  have eq : readMask z.value.1 = accepted p w (fun e => e ∈ (univ : Finset (Fin m))) := by
    ext i
    simp only [readMask,mem_filter,mem_univ,true_and]
    exact (numbered_spec p w fit).1 i
  let a := signedFinish B T cover u w p old b z.value.1 eq z.value.2 fit.1 hm fit.2
  (⟨a.value,z.gates+a.gates⟩ : Output (Option (URMForestLift.Reduction.Output.Entry B.card)))

/-- Compare the row, its sign and the charge, including failed scans. -/
theorem emitScan_eq (fit : FitsScan b v w) (hu : ∀ x, u x ≤ 7*b+1) (hm : m ≤ 7*b+1) :
    emitScan B T cover u w p old fit hm =
      ⟨URMForestLift.Reduction.Output.runAll B T cover u w p old,
        testPrice m (depth b) + (compressionPrice v m (depth b) +
          (projectionPrice b v m + (rankPrice v m (depth b) + columnPrice v m (depth b))))⟩ := by
  have finish (a : Bus m) (eq : readMask a = accepted p w (fun e => e ∈ (univ : Finset (Fin m))))
      (pass : Bool) := signedFinish_eq B T cover u w p old a eq pass fit.1 hm hu fit.2
  simp only [emitScan,finish]
  rw [numbered_gates,finishMask_eq]
  have ok := (numbered_spec p w fit).2
  simpa only [readMask,mem_filter,mem_univ,true_and,(numbered_spec p w fit).1] using ok

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.finishMask_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.signedFinish_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.emitScan_eq
