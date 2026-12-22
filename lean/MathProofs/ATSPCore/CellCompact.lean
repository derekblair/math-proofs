import MathProofs.ATSPCore.CellShareFallbackKit

/-! One stored fallback for the entire recovery. The extra body has no
formal inputs, so its calls bind all unused parameters to the found bit. -/
noncomputable section
namespace ATSPCore.Cells
open Circuit
open scoped Classical
set_option synthInstance.maxSize 256

lemma Cmd.rename_self {A : Type} (p : Cmd A) : p.rename id = p := by
  induction p <;> simp_all [Cmd.rename]

variable {V I : Type} [Fintype V] [Fintype I] {b e : ℕ}
local notation "n₀" => Fintype.card V

abbrev Compact (V I : Type) [Fintype V] [Fintype I] (b e : ℕ) :=
  SCmd (RunCell V I b e) (Option (Fin (Fintype.card V + 1))) (V ⊕ V)

def fallCall : Compact V I b e := .call none (fun _ => foundAt)

variable [DecidableEq V]

def compactCont (o : Emit.Order V) : Compact V I b e :=
  if 1 < n₀ then
    .seq (.ofCmd (tallyCmd I b e o)) (.seq (.ofCmd (flagCmd V I b e))
      (.test bigAt (.pick depthAt (fun _ => fallCall) 0 (n₀-1)) fallCall))
  else .ofCmd (each (lanes e) fun l => put l.isNone (answerAt l))

variable [Emit.Enum V] [Emit.Enum I] [DecidableEq I]

variable (I b) in
def compactBody (o : Emit.Order V) (c : Arithmetic e) (j : ℕ) :
    Option (Fin (n₀ + 1)) → Cmd ((V ⊕ V) ⊕ RunCell V I b e)
  | none => (fallFirst I o c j).rename Sum.inr
  | some t => recoverBody V I b e o t

def compactRecover (o : Emit.Order V) (J K : ℕ) : Compact V I b e :=
  .seq (((shareFront V I b o J K).rename Sum.inl).reindex some)
    (.test foundAt (compactCont o) (.ofCmd (clearScalar answerAt)))

theorem compact_inline (o : Emit.Order V) (J K : ℕ) (c : Arithmetic e) (j : ℕ) :
    (compactRecover o J K).inline (compactBody I b o c j) =
      recoverCmd o J K c j (fun _ => fallFirst I o c j) := by
  have call : fallCall.inline (compactBody I b o c j) = fallFirst I o c j := by
    rw [fallCall, SCmd.inline, compactBody, Cmd.rename_rename]
    exact Cmd.rename_self _
  rw [← share_recover]
  simp only [compactRecover, shareRecover, SCmd.inline, SCmd.inline_reindex, SCmd.inline_ofCmd]
  congr 2
  unfold compactCont continueCmd
  split <;> simp only [SCmd.inline, SCmd.inline_pick, SCmd.inline_ofCmd, call]

end ATSPCore.Cells
