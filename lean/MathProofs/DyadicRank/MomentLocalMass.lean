import MathProofs.DyadicRank.MomentObstructionRoot
import MathProofs.DyadicRank.MomentTraceSize

/-! Count reports only at the nodes which split the active roles.
At a node take the worse of continuing unchanged and paying for
one split. A single role can only continue unchanged. -/
noncomputable section
namespace DyadicRank.MomentLocal
open MomentTrace (extra scale)
variable {V : Type} [DecidableEq V] (N : V → List V)

def letters (vs : List V) :=
  (MomentObstruction.alphabet N (left vs).toFinset (right vs).toFinset).card

theorem letters_pos (vs : List V) : 1 ≤ letters N vs :=
  Finset.card_pos.mpr ⟨∅,Finset.mem_insert_self _ _⟩

def mass : ℕ → List V → ℕ → ℕ
  | 0, _, _ => 1
  | d+1, vs, a =>
    let both := fun j => mass d (left vs) j + mass d (right vs) j
    max (both a) (letters N vs ^ extra (a-1) * both (a-1))

theorem mass_pos (d : ℕ) (vs : List V) (a : ℕ) : 1 ≤ mass N d vs a := by
  induction d generalizing vs with
  | zero => exact le_rfl
  | succ d ih =>
    rw [mass]
    exact ((ih (left vs)).trans (Nat.le_add_right _ _)).trans (le_max_left _ _)

theorem mass_mono (d : ℕ) (vs : List V) {a b : ℕ} (h : a ≤ b) :
    mass N d vs a ≤ mass N d vs b := by
  induction d generalizing vs a b with
  | zero => exact le_rfl
  | succ d ih =>
    have he : extra (a-1) ≤ extra (b-1) := by unfold extra; split_ifs <;> omega
    have ht := Nat.sub_le_sub_right h 1
    rw [mass,mass N (d+1) vs b]
    exact max_le_max (Nat.add_le_add (ih _ h) (ih _ h))
      (Nat.mul_le_mul (Nat.pow_le_pow_right (letters_pos N vs) he)
        (Nat.add_le_add (ih _ ht) (ih _ ht)))

def growth (k d a : ℕ) := (scale k * (d+1))^a
def budget (k d : ℕ) (vs : List V) (a : ℕ) := mass N d vs a * growth k d a

theorem budget_pos (k d : ℕ) (vs : List V) (a : ℕ) : 1 ≤ budget N k d vs a :=
  Nat.mul_le_mul (mass_pos N d vs a) (show 1 ≤ growth k d a by unfold growth scale; change 0 < _; positivity)

theorem budget_mono (k d : ℕ) (vs : List V) {a b : ℕ} (h : a ≤ b) :
    budget N k d vs a ≤ budget N k d vs b :=
  Nat.mul_le_mul (mass_mono N d vs h)
    (Nat.pow_le_pow_right (show 0 < scale k * (d+1) by unfold scale; positivity) h)

end DyadicRank.MomentLocal
