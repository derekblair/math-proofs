import MathProofs.DyadicRank.StoredTrafficPacked

/-! The physical numbering starts with all sites in role-major order,
then the scratch registers, starting with the designated answer.
There is at least one register even for the empty host. -/
noncomputable section
namespace DyadicRank.StoredNumber
open StoredJet (Site)
open StoredBias (number locate number_locate locate_number)
open Tape.Formula (File slot)
variable {n p k : ℕ}

abbrev Reg (n p k : ℕ) := File (Site n p) k

abbrev Addr (n p k : ℕ) := Fin (Fintype.card (Reg n p k))

theorem card (n p k : ℕ) : Fintype.card (Reg n p k) = (2+p)*n+(k+1) := by
  simp only [Reg,File,Fintype.card_sum,StoredTraffic.card,Fintype.card_fin]

def place : Reg n p k → Addr n p k
  | .inl i => ⟨(number i).val,by rw [card]; have := (number i).isLt; omega⟩
  | .inr i => ⟨(2+p)*n+i.val,by rw [card]; exact Nat.add_lt_add_left i.isLt _⟩

def unplace (j : Addr n p k) : Reg n p k :=
  if h : j.val < (2+p)*n then .inl (locate (⟨j.val,h⟩ : Fin ((2+p)*n))).1
  else .inr ⟨j.val-(2+p)*n,by have ht := j.isLt.trans_eq (card n p k); omega⟩

theorem unplace_place (i : Reg n p k) : unplace (place i) = i := by
  cases i with
  | inl i =>
    simp only [unplace,place,dite_eq_left (number i).isLt,Fin.eta,locate_number]
  | inr i =>
    have h : ¬ (2+p)*n+i.val < (2+p)*n := by omega
    simp only [unplace,place,dite_eq_right h,Nat.add_sub_cancel_left,Fin.eta]

theorem place_unplace (j : Addr n p k) : place (unplace j) = j := by
  apply Fin.ext
  unfold unplace
  split
  · simp only [place,number_locate]
  · simp only [place]
    omega

theorem answer (n p k : ℕ) :
    (place (slot (Site n p) k 0)).val = (2+p)*n := by
  simp [slot,place]

def layout (n p k : ℕ) : Reg n p k ≃ Addr n p k :=
  ⟨place,unplace,unplace_place,place_unplace⟩

end DyadicRank.StoredNumber
