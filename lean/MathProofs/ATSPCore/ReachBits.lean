import MathProofs.ATSPCore.Decision
import MathProofs.ATSPCore.Flood

/-! A fixed number of layers suffices even when the allowed universe
is an input mask. Every layer materializes exactly one new mask. -/
namespace ATSPCore.Circuit
open Finset
open scoped Classical
variable {X V : Type} {G : Bank X} {k t : ℕ}
  {U : X → Finset V} {p : X → V → Prop} {e : X → V → V → Prop}

lemma saturated (A : Finset V) (s : V → Prop) (f : V → V → Prop) (h : A.card ≤ k) :
    flood A s f k = reach A s f := by
  induction k, h using Nat.le_induction with
  | base => rfl
  | succ _ _ ih => rw [flood,ih,flood_fixed]

def floodStep (n : ℕ) := n*(n*3+6)
def floodFee (n t : ℕ) := n*(t+2)+n*floodStep n

variable [Fintype V]
local notation "n" => Fintype.card V

theorem reachBits (u : ∀ i, Has G 1 (fun x => i ∈ U x))
    (s : ∀ i, Has G t (fun x => p x i))
    (a : ∀ i j, Has G 1 (fun x => e x i j)) :
    Makes G (floodFee n t) (mask fun x => reach (U x) (p x) (e x)) := by
  have all (j : ℕ) : Makes G (n*(t+2)+j*floodStep n)
      (mask fun x => flood (U x) (p x) (e x) j) := by
    induction j with
    | zero =>
      rw [zero_mul,add_zero]
      apply make
      intro v
      have h := (u v).bin (s v) And
      exact (h.mono (show _ ≤ t+2 by omega)).convert (by simp [flood])
    | succ j ih =>
      let R := fun x => flood (U x) (p x) (e x) j
      have sub : G ⊆ G ∪ mask R := Set.subset_union_left
      have old := member (selfMask G R)
      rw [Nat.succ_mul,← Nat.add_assoc]
      apply ih.keep
      apply make
      intro v
      have arc (i : V) := (old i).bin ((a i v).weaken sub) And
      have h := (old v).bin (((u v).weaken sub).bin (any _ arc) And) Or
      exact (h.mono (show _ ≤ n*3+6 by omega)).convert (by simp [flood,spread,R])
  have eq : (fun x => flood (U x) (p x) (e x) n) = fun x => reach (U x) (p x) (e x) :=
    funext fun x => saturated _ _ _ (card_le_univ _)
  rw [← eq]
  exact all n

end ATSPCore.Circuit
