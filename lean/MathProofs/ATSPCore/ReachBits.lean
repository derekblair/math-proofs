import MathProofs.ATSPCore.Decision
import MathProofs.ATSPCore.Flood

/-! A fixed number of layers suffices even when the allowed universe
is an input mask. Every layer materializes exactly one new mask. -/
namespace ATSPCore.Circuit
open Finset Emit
variable {X V : Type} {G : Bank X} {k t : ℕ}
  {U : X → Finset V} {p : X → V → Prop} {e : X → V → V → Prop}

lemma saturated (A : Finset V) (s : V → Prop) (f : V → V → Prop) (h : A.card ≤ k) :
    flood A s f k = reach A s f := by
  induction k, h using Nat.le_induction with
  | base => rfl
  | succ _ _ ih => rw [flood,ih,flood_fixed]

def floodStep (n : ℕ) := n*(n*3+6)
def floodFee (n t : ℕ) := n*(t+2)+n*floodStep n

variable [Fintype V] [Enum V] [DecidableEq V]
local notation "n" => Fintype.card V

/-- The first `j` flood layers, each stored as one mask. -/
def floodLayers (u : ∀ i, Has G 1 (fun x => i ∈ U x))
    (s : ∀ i, Has G t (fun x => p x i))
    (a : ∀ i j, Has G 1 (fun x => e x i j)) : (j : ℕ) →
    Makes G (n*(t+2)+j*floodStep n) (mask fun x => flood (U x) (p x) (e x) j)
  | 0 => (make _ fun v => (((u v).bin (s v) And).mono (show _ ≤ t+2 by omega)).convert
      (by simp [flood])).mono (by simp)
  | j+1 =>
    let R : V → Wire X := fun v x => v ∈ flood (U x) (p x) (e x) j
    let sub : Into G (G ∪ Bank.of R) := Into.left
    let old := member (G := G ∪ Bank.of R) Into.right
    ((floodLayers u s a j).keep (make _ fun v =>
      let arc (i : V) := (old i).bin ((a i v).weaken sub) And
      (((old v).bin (((u v).weaken sub).bin (any _ arc) And) Or).mono
        (show _ ≤ n*3+6 by omega)).convert (by simp [flood,spread,R]))).mono
      (le_of_eq (by unfold floodStep; ring))

def reachBits (u : ∀ i, Has G 1 (fun x => i ∈ U x))
    (s : ∀ i, Has G t (fun x => p x i))
    (a : ∀ i j, Has G 1 (fun x => e x i j)) :
    Makes G (floodFee n t) (mask fun x => reach (U x) (p x) (e x)) :=
  (floodLayers u s a n).recast fun _ x => by
    dsimp only
    rw [saturated _ _ _ (card_le_univ (U x))]

end ATSPCore.Circuit
