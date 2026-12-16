import MathProofs.ATSPCore.Family

/-! Keep the capped index across the search. This version consumes
only port bits and the parameter lists. Its continuation reads the selected
kit at that index, without evaluating the full binary integer. -/
noncomputable section
namespace ATSPCore.Meter
open Finset Circuit
open scoped Classical
variable {V I X Y : Type} {b L k m n a t u p q w : ℕ}

variable [Fintype V] [Fintype I]
local notation "N₀" => Fintype.card V

def findCore (o : Emit.Order V) (s : Shelf V I b) (x : Address V I b → Bool)
    (depth budget : List Bool) :=
  encoded o (fun i => (s.2 i).1.val) x depth budget

def compute (o : Emit.Order V) (s : Shelf V I b) (x : Address V I b → Bool)
    (depth budget : List Bool) :=
  (decode (N₀-1) depth).seq (N₀+1) fun t =>
    let row := s.2 (addressOf N₀ t)
    let search := (decode N₀ budget).seq (N₀+1) fun d =>
      Run.pre 1 1 (traverse o row.1.val x d (fun _ => true))
    recoverRun row.2 s.1.val x search

theorem continuation (o : Emit.Order V) (s : Shelf V I b) (x : Address V I b → Bool)
    (depth budget : List Bool) :
    let r := recoverRun (kitFor s (number depth)) s.1.val x (findCore o s x depth budget)
    let p := compute o s x depth budget
    p.value = r.value ∧ p.ticks = r.ticks ∧ p.peak ≤ N₀+1+r.peak := by
  have e : addressOf N₀ (decode (N₀-1) depth).value =
      (⟨cap V (number depth),Nat.lt_succ_of_le (by unfold cap; omega)⟩ : Fin (N₀+1)) := by
    apply Fin.ext
    simp only [addressOf,cap,(decode_ok (N₀-1) depth).1]
    omega
  simp only [compute,findCore,encoded,recoverRun,kitFor,Run.seq,add_assoc]
  rw [e]
  refine ⟨rfl,rfl,?_⟩
  omega

end ATSPCore.Meter
