import MathProofs.DyadicRank.StoredPadSize
import MathProofs.DyadicRank.StoredPadKernel
import MathProofs.DyadicRank.StoredNumberLayout

/-! All callee registers, even writable inputs, lie above slot zero.
Initialize in address order so each formula may use later slots. -/
noncomputable section
namespace DyadicRank.StoredPad
open StoredJet (Site)
open StoredNumber (Reg place unplace)
open StoredBind (Aux index)
open Tape (Formula)
open Tape.Formula (File slot slot_ne)
variable {m p k h d : ℕ} {I : Type}

def positions (d : ℕ) : List (Aux d) := (List.finRange d).map (Prod.mk false)

theorem ordered (d : ℕ) : (positions d).Pairwise (fun a b => index a < index b) := by
  rw [positions,List.pairwise_map]
  exact (List.pairwise_lt_finRange d).imp fun {i j} h =>
    Nat.succ_lt_succ (Nat.add_lt_add_left (show i.val < j.val from h) 0)

def seed (f : Site m p → Formula I) : Reg m p k → Formula I
  | .inl i => f i
  | .inr _ => .lit 0

def initRow (k : ℕ) (f : Site m p → Formula I)
    (a : Aux (Fintype.card (Reg m p k))) := seed f (unplace (n := m) (p := p) (k := k) a.2)

def port (I : Type) (d : ℕ) (i : Reg m p k) : File I d :=
  slot I d ((place i).val+1)

theorem port_injective (hd : Fintype.card (Reg m p k) ≤ d) :
    Function.Injective (port (m := m) (p := p) (k := k) I d) := by
  intro i j he
  have hi : (place i).val+1 ≤ d := Nat.le_trans (place i).isLt hd
  have hj : (place j).val+1 ≤ d := Nat.le_trans (place j).isLt hd
  rcases lt_trichotomy (place i).val (place j).val with hl|hu|hr
  · exact (slot_ne I (Nat.succ_lt_succ hl) hj he).elim
  · exact (StoredNumber.layout m p k).injective (Fin.ext hu)
  · exact (slot_ne I (Nat.succ_lt_succ hr) hi he.symm).elim

theorem init_small (k : ℕ) (hh : 1 ≤ h) {f : Site m p → Formula I}
    (hf : ∀ i, Small h (f i)) (a : Aux (Fintype.card (Reg m p k))) :
    Small h (initRow k f a) := by
  unfold initRow
  cases unplace (n := m) (p := p) (k := k) a.2 with
  | inl i => exact hf i
  | inr j => exact small_zero hh

end DyadicRank.StoredPad
