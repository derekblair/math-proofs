import URMForestProjection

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

/-- Give the sign circuit the surviving original identifiers. On a
failed scan the sign output is unused and the edge mask is empty. -/
def signedFinish (b : ℕ) (s : Finset (Fin m))
    (eq : s = accepted p w (fun e => e ∈ (univ : Finset (Fin m)))) (pass : Bool) :
    Output (Option (URMForestLift.Reduction.Output.Entry B.card)) :=
  if pass then
    let g := (accepted_on p w (fun e => e ∈ (univ : Finset (Fin m)))).toTree univ s
      (fun i => by rw [eq]) (by intro i _; exact ⟨mem_univ _,mem_univ _⟩)
    let t := (compress w T g (subset_univ _)).tree
    let z := projectionBit old T t.edges u w b
    ⟨some ⟨_,_,URMForestLift.Reduction.Output.row B T t cover u w,polarity z.value⟩,z.gates⟩
  else
    ⟨none,(projectionBit old T ∅ u w b).gates⟩

theorem signedFinish_eq (s : Finset (Fin m))
    (eq : s = accepted p w (fun e => e ∈ (univ : Finset (Fin m)))) (pass : Bool)
    (hu : ∀ x, u x ≤ 7*b+1) (hw : ∀ i, (ofLex (w i)).1 ≤ 7*b+1) :
    signedFinish B T cover u w p old b s eq pass =
      ⟨finishMask B T cover u w p old s eq pass,projectionPrice b v m⟩ := by
  have charge (H : Finset (Fin m)) := projectionBit_spec old T H u w hu hw
  cases pass <;>
    simp only [signedFinish,finishMask,Bool.false_eq_true,if_false,if_true,
      projectionBit_gates,charge,
      URMForestLift.Reduction.Output.entry]

def emitScan (fit : FitsScan b v w) :=
  let z := numbered b p w
  let s := univ.filter (fun i => z.value.1 i = true)
  have eq : s = accepted p w (fun e => e ∈ (univ : Finset (Fin m))) := by
    ext i
    simp only [s,mem_filter,mem_univ,true_and]
    exact (numbered_spec p w fit).1 i
  let a := signedFinish B T cover u w p old b s eq z.value.2
  (⟨a.value,z.gates+a.gates⟩ : Output (Option (URMForestLift.Reduction.Output.Entry B.card)))

/-- The counted sign wire supplies the entry's actual projection
factor. Both circuits are charged even on a failed scan. -/
theorem emitScan_eq (fit : FitsScan b v w) (hu : ∀ x, u x ≤ 7*b+1) :
    emitScan B T cover u w p old fit =
      ⟨URMForestLift.Reduction.Output.runAll B T cover u w p old,
        testPrice m (depth b) + projectionPrice b v m⟩ := by
  have finish (s : Finset (Fin m)) (eq : s = accepted p w (fun e => e ∈ (univ : Finset (Fin m))))
      (pass : Bool) := signedFinish_eq B T cover u w p old s eq pass hu fit.2
  simp only [emitScan,finish]
  rw [numbered_gates,finishMask_eq]
  have ok := (numbered_spec p w fit).2
  simpa only [mem_filter,mem_univ,true_and,(numbered_spec p w fit).1] using ok

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.finishMask_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.signedFinish_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.emitScan_eq
