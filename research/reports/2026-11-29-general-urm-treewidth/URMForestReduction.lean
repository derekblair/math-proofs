import URMForestCompress
import URMForestGatherEntry

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open Finset
variable {v m d : ℕ}

theorem startFrame_fail (d : ℕ) (a : Bus m) (p : Fin m → Fin v × Fin v) :
    (startFrame v (endWords d p) a false).value = frameOf d (rejectedTree p) := by
  have empty {n : ℕ} : maskBits (∅ : Finset (Fin n)) = fun _ => false := by
    funext i
    simp [maskBits]
  simp only [startFrame,frameOf,rejectedTree,empty,Bool.false_and]

theorem compressMask_fail (hv : v < 2^d) (hm : m < 2^d) (T : Finset (Fin v))
    (p : Fin m → Fin v × Fin v) (s : Fin m → Bus (d+1)) (a : Bus m) :
    (compressMask (maskBits T) (endWords d p) s a false).value =
      frameOf d (rejectedTree p) := by
  have done : ¬ (URMForestLift.Reduction.candidates (rejectedTree p) T).Nonempty := by
    simp [URMForestLift.Reduction.candidates,rejectedTree]
  simp only [compressMask,startFrame_fail,compressRounds_stop hv hm (rejectedTree p) T s done]

variable (T : Finset (Fin v)) (p : Fin m → Fin v × Fin v) (w : Fin m → Weight)
    (a : Bus m) (eq : readMask a = accepted p w (fun e => e ∈ (univ : Finset (Fin m))))

/-- Specification only. A failed scan leaves the original endpoints
and no live positions. -/
def reducedTree (pass : Bool) : SmallTree v m :=
  let g := (accepted_on p w (fun e => e ∈ (univ : Finset (Fin m)))).toTree univ (readMask a)
    (fun i => by rw [eq]) (by intro i _; exact ⟨mem_univ _,mem_univ _⟩)
  if pass then (compress w T g (subset_univ _)).tree else rejectedTree p

theorem compressMask_value (hv : v < 2^d) (hm : m < 2^d)
    (hw : ∀ i, (ofLex (w i)).1 < 2^d) (pass : Bool) :
    (compressMask (maskBits T) (endWords d p) (fun i => word d (w i)) a pass).value =
      frameOf d (reducedTree T p w a eq pass) := by
  cases pass with
  | false => exact compressMask_fail hv hm T p (fun i => word d (w i)) a
  | true =>
    let g := (accepted_on p w (fun e => e ∈ (univ : Finset (Fin m)))).toTree univ (readMask a)
      (fun i => by rw [eq]) (by intro i _; exact ⟨mem_univ _,mem_univ _⟩)
    exact compressMask_pass hv hm w hw T a g rfl rfl (compress w T g (subset_univ _)).trace

/-- Read the computed forest, using the reference result only in the
erased proof that the output frame represents a tree. -/
def wiredCompression (hv : v < 2^d) (hm : m < 2^d)
    (hw : ∀ i, (ofLex (w i)).1 < 2^d) (pass : Bool) : Output (SmallTree v m) :=
  let z := compressMask (maskBits T) (endWords d p) (fun i => word d (w i)) a pass
  have valid : ∃ t, z.value = frameOf d t :=
    ⟨_,compressMask_value T p w a eq hv hm hw pass⟩
  ⟨decodeFrame hv z.value valid,z.gates⟩

theorem wiredCompression_eq (hv : v < 2^d) (hm : m < 2^d)
    (hw : ∀ i, (ofLex (w i)).1 < 2^d) (pass : Bool) :
    wiredCompression T p w a eq hv hm hw pass =
      ⟨reducedTree T p w a eq pass,compressionPrice v m d⟩ := by
  have data := compressMask_value T p w a eq hv hm hw pass
  have read := decodeFrame_eq hv _ ⟨_,data⟩ (reducedTree T p w a eq pass) data
  simp only [wiredCompression,read,compressMask_gates]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.startFrame_fail
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.compressMask_fail
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.compressMask_value
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.wiredCompression_eq
