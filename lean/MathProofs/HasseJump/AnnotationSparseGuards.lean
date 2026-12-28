import MathProofs.HasseJump.AnnotationSparseRoot
import MathProofs.HasseJump.AnnotationNames

/-! # Testing supported entries, free slots and closed reports -/

namespace HasseJump.Clique.Verifier.Sparse

variable {K : Type}

def shut (s : Store (Ports K)) : Bool :=
  decide (∀ out, ¬ occupied s.1 (slot out) = true)

theorem shut_iff (s : Store (Ports K)) : shut s = true ↔ Closed (decode id s) := by
  rw [shut,decide_eq_true_eq]
  exact forall_congr' fun out => not_congr (occupied_iff s.1
    (show Reads id (slot out) (fun i => slot out i = true) from fun _ => Iff.rfl))

variable [DecidableEq K]

def flagAt (i : K) (out : Bool) (c : Ports K) := decide (c.1 = i ∧ slot out c = true)

theorem flagAt_spec (i : K) (out : Bool) :
    Reads id (flagAt i out) (fun c => c.1 = i ∧ slot out c = true) :=
  fun _ => decide_eq_true_iff

variable [Fintype K]

def room (s : Store (Ports K)) : Bool :=
  decide (∀ i out, ¬ incident s.1.apart (flagAt i out) (flagAt i out) = true)

theorem room_iff (s : Store (Ports K)) : room s = true ↔ Capacity (decode id s) := by
  rw [room,decide_eq_true_eq]
  exact forall_congr' fun i => forall_congr' fun out =>
    not_congr (incident_iff _ (flagAt_spec i out) (flagAt_spec i out))

def backed (p : Panel K) (s t : Store (Ports K)) : Bool :=
  decide (∀ i j, p i j = true →
    occupied s.1 (flagAt i true) = true ∧ occupied t.1 (flagAt j false) = true)

theorem backed_iff (p : Panel K) (s t : Store (Ports K)) :
    backed p s t = true ↔ Supported (request p) (decode id s) (decode id t) := by
  rw [backed,decide_eq_true_eq]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  have eq := and_congr (occupied_iff s.1 (flagAt_spec i true))
    (occupied_iff t.1 (flagAt_spec j false))
  exact ⟨fun f h => eq.mp (f h),fun f h => eq.mpr (f h)⟩

def guardBit (p q : Panel K) (s t : Store (Ports K)) := backed p s t && backed q t s

theorem guardBit_iff (p q : Panel K) (s t : Store (Ports K)) :
    guardBit p q s t = true ↔ Guard (request p) (request q) (decode id s) (decode id t) := by
  rw [guardBit,Bool.and_eq_true,backed_iff,backed_iff,Guard]

end HasseJump.Clique.Verifier.Sparse
