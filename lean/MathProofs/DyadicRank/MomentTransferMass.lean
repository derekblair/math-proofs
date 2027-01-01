import MathProofs.DyadicRank.MomentTransferRows
import MathProofs.DyadicRank.MomentFloorSize

/-! Only proper splits pay the extra alphabet factor. The distortion
of the local estimate therefore depends on arity, independently of depth. -/
noncomputable section
namespace DyadicRank.MomentTransfer
open MomentLocal (mass letters root stretch degree_pred)
open MomentTrace (degree extra)
open MomentPrune (Masks prune)
open Route (Input)
variable {n : ℕ}

def loss (a : ℕ) := 3^degree a

theorem mass_le (s : Masks n) (N : Input n) (d : ℕ) (vs : List (Fin n)) (a : ℕ) :
    mass (prune s N) d vs a ≤ loss a * mass N d vs a := by
  induction d generalizing vs a with
  | zero =>
    rw [mass,mass,Nat.mul_one]
    unfold loss
    exact pow_pos (by decide : 0 < 3) _
  | succ d ih =>
    have hb : letters (prune s N) vs ≤ 3*letters N vs :=
      (Nat.le_add_right _ 2).trans (letters_bound s N vs)
    have hs (j : ℕ) : mass (prune s N) d (left vs) j + mass (prune s N) d (right vs) j ≤
        loss j * (mass N d (left vs) j + mass N d (right vs) j) :=
      (Nat.add_le_add (ih _ j) (ih _ j)).trans_eq (Nat.mul_add _ _ _).symm
    simp only [mass]
    refine max_le ((hs a).trans (Nat.mul_le_mul_left _ (le_max_left _ _))) ?_
    refine le_trans ?_ (Nat.mul_le_mul_left _ (le_max_right _ _))
    refine (Nat.mul_le_mul (Nat.pow_le_pow_left hb (extra (a-1))) (hs (a-1))).trans_eq ?_
    rw [mul_pow,loss,loss,← degree_pred a,pow_add]
    ring

theorem root_le (s : Masks n) (o : Order (Fin n)) (N : Input n) (p : ℕ) :
    root o (prune s N) p ≤ loss (2+p)*root o N p :=
  mass_le s N _ _ _

theorem length_le (s : Masks n) (o : Order (Fin n)) (N : Input n) (p : ℕ) :
    MomentWire.length o (prune s N) p ≤
      loss (2+p) * MomentWire.length o N p * stretch (Batch.bits n) p :=
  (MomentFloor.sandwich o (prune s N) p).2.trans
    (Nat.mul_le_mul_right _ ((root_le s o N p).trans
      (Nat.mul_le_mul_left _ (MomentFloor.sandwich o N p).1)))

end DyadicRank.MomentTransfer
