import MathProofs.DyadicRank.MomentTwinMinimum
import MathProofs.DyadicRank.MomentTicketList
import MathProofs.DyadicRank.MomentIslandRows

/-! Recognize complete bipartite components without traversing
components. Test the neighbours against the first label in each
list. Isolates pass both tests and go to the block side. -/
noncomputable section
namespace DyadicRank.MomentPeel
open Arena (Word)
open Batch (bits)
open MomentTwin (canonical canonical_left)
open Route (Input)
variable {n : ℕ}

def labels (N : Input n) (x : Fin n) := MomentTicket.field ((canonical N).left x)

theorem labels_eq (N : Input n) (x y : Fin n) :
    labels N x = labels N y ↔ (N x).toFinset = (N y).toFinset := by
  rw [← canonical_left]
  exact ⟨fun h => Fin.ext (congrArg (fun z : Word (bits n) => z.val) h),
    congrArg MomentTicket.field⟩

def same (a : Fin n → Word (bits n)) : List (Fin n) → Bool
  | [] => true
  | x :: xs => xs.all fun y => decide (a x = a y)

theorem same_iff (a : Fin n → Word (bits n)) (xs : List (Fin n)) :
    same a xs = true ↔ ∀ x ∈ xs, ∀ y ∈ xs, a x = a y := by
  cases xs with
  | nil => simp [same]
  | cons z zs =>
    simp only [same,List.all_eq_true,decide_eq_true_eq]
    constructor
    · intro h
      have hz (x : Fin n) (hx : x ∈ z :: zs) : a z = a x :=
        (List.mem_cons.mp hx).elim (fun e => congrArg a e.symm) (h x)
      exact fun x hx y hy => (hz x hx).symm.trans (hz y hy)
    · exact fun h y hy => h z List.mem_cons_self y (List.mem_cons_of_mem _ hy)

def flags (N : Input n) (a : Fin n → Word (bits n)) (x : Fin n) := same a (N x)

def select (N : Input n) (u : Fin n → Bool) (x : Fin n) := !(u x && (N x).all u)

def colour (N : Input n) := select N (flags N (labels N))

def Uniform (N : Input n) (x : Fin n) :=
  ∀ y ∈ N x, ∀ z ∈ N x, (N y).toFinset = (N z).toFinset

theorem flags_iff (N : Input n) (x : Fin n) :
    flags N (labels N) x = true ↔ Uniform N x := by
  simp only [flags,same_iff,labels_eq,Uniform]

theorem peel_iff (N : Input n) (x : Fin n) :
    colour N x = false ↔ Uniform N x ∧ ∀ y ∈ N x, Uniform N y := by
  simp [colour,select,List.all_eq_true,flags_iff]

end DyadicRank.MomentPeel
