import MathProofs.ATSPCore.CellFallbackKit
import MathProofs.ATSPCore.CellShareRecover
namespace ATSPCore.Build
open Circuit ATSPCore.Cells
open scoped Classical
set_option synthInstance.maxSize 256

variable (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I]
  [DecidableEq V] [DecidableEq I] (b e : ℕ)

/-- The shared front end with a single common room for all depth kits.
The stored main still contains the inlined fallback copies. -/
theorem sLaidOut_recover_fallback (o : Emit.Order V) (J K : ℕ) (c : Arithmetic e) (j : ℕ) :
    let opt : ℕ → Cmd (RunCell V I b e) := fun _ => fallFirst I o c j
    let C := fallCode (Fintype.card V) e (Fintype.card V) j + 2
    let W := 3 * C
    let v := evalWidth o.items.length (Fintype.card V)
    SLaidOut (Emit.Order.sum o o).items (shareRecover o J K c j opt) (recoverBody V I b e o)
      (shareRecoverRoomBound (Fintype.card V) (Fintype.card I) b J K e j W)
      (shareRecoverCode (Fintype.card V) (Fintype.card I) b J K e j C)
      (recoverWidth (Fintype.card V) o.items.length v)
      (bodyRoomBound (Fintype.card (Address V I b)) (Fintype.card V)
        (obstructionGates (Fintype.card V) (Fintype.card I) b (Fintype.card V)))
      (2 * obstructionGates (Fintype.card V) (Fintype.card I) b (Fintype.card V) +
        2 * Fintype.card V + 3) (recoverWidth (Fintype.card V) o.items.length v) := by
  let p : Cmd (RunCell V I b e) := fallFirst I o c j
  have h := fallFirst_size (b := b) (I := I) o c j
  exact sLaidOut_recover V I b e o J K c j (fun _ => p) p.cells (fun _ => h)
    (fun _ => fallFirst_top V I b e o c j fun a =>
      (fall_top o c (Fintype.card V) j a).trans
        ((eval_top o o c (Fintype.card V) j).trans (eval_top_le _ _)))
    (fun _ => Finset.Subset.refl _) (p.card_cells_le_size_mul.trans (Nat.mul_le_mul_left 3 h))

end ATSPCore.Build
