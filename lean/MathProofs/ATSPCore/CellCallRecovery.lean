import MathProofs.ATSPCore.CellCall
import MathProofs.ATSPCore.CellShareFall

/-! Two levels of direct calls for recovery. Search engines and arithmetic
are leaves. The fallback has no formal inputs and uses the caller's store. -/
namespace ATSPCore.Cells
open Circuit Finset
open scoped Classical
set_option synthInstance.maxSize 256

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
  [Emit.Enum V] [Emit.Enum I] {b e : ℕ}
local notation "n₀" => Fintype.card V

variable (I b) in
def recoveryHandler (o : Emit.Order V) (c : Arithmetic e) (j : ℕ) :
    Handler (RunCell V I b e) (RunCell V I b e) (Option (Fin (n₀+1))) (V ⊕ V)
  | none, _ => Exec id (leaf id (firstBody I c)) (shareFirst o j I)
  | some i, ρ => leaf id (recoverBody V I b e o) i ρ

theorem recovery_implements (o : Emit.Order V) (c : Arithmetic e) (j : ℕ) :
    Implements id (recoveryHandler I b o c j) (compactBody I b o c j) := by
  intro i ρ s z t
  cases i with
  | some i => exact leaf_implements id (recoverBody V I b e o) i ρ s z t
  | none =>
    rw [compactBody, Cmd.rename_rename, show (id ∘ SCmd.bind ρ) ∘ Sum.inr = id from rfl]
    rw [← share_first]
    exact exec_iff (leaf_implements id _)

theorem direct_recovery (o : Emit.Order V) (J K : ℕ) (c : Arithmetic e) (j : ℕ)
    (s z : Store (RunCell V I b e)) (t : ℕ) :
    Runs (recoverCmd o J K c j (fun _ => fallFirst I o c j)) s z t ↔
      ∃ d, Exec id (recoveryHandler I b o c j) (compactRecover o J K) s z t d := by
  rw [← exec_iff (recovery_implements o c j), Cmd.rename_self, compact_inline]

theorem recovery_calls (o : Emit.Order V) (J K : ℕ) (c : Arithmetic e) (j : ℕ)
    {s z : Store (RunCell V I b e)} {t d : ℕ}
    (r : Exec id (recoveryHandler I b o c j) (compactRecover o J K) s z t d) :
    d ≤ (t+1)*((compactRecover (I := I) (b := b) (e := e) o J K).calls *
      ((shareFirst (b := b) (e := e) o j I).calls + 1)) := by
  apply Exec.bound _ r
  intro i ρ s z t d a
  cases i with
  | some i =>
    rw [recoveryHandler] at a
    rw [leaf_zero a]
    exact Nat.zero_le _
  | none =>
    rw [recoveryHandler] at a
    have h := Exec.bound (k := 0) (fun _ _ _ _ _ _ x => by
      rw [leaf_zero x]; exact Nat.zero_le _) a
    simpa using h

end ATSPCore.Cells
