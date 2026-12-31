import MathProofs.DyadicRank.StoredTransitSize
import MathProofs.DyadicRank.StoredLayerShare

/-! A doubled-host source fits the existing frame bank. Its last
read precedes the first staged frame. The source and frame banks
of the signed program remain disjoint throughout. -/
noncomputable section
namespace DyadicRank.StoredTransit
open StoredJet (Program)
open StoredLayer (share footprint)
open StoredRam (address registers)
open StoredSource (capacity)
open StoredBatch.Packed (space stride)
open Batch (bits lt_two_pow)
variable {n p b L : ℕ} {P : Program (n+n) p}

theorem half (hp : 3 ≤ p) (L : ℕ) : share p L * 2 ≤ L := by
  have hf : 2 ≤ p.factorial := Nat.factorial_le (show 2 ≤ p by omega)
  exact (Nat.mul_le_mul_left (share p L) hf).trans (Nat.div_mul_le_self _ _)

theorem reuse (hp : 3 ≤ p) (hb : 1 ≤ b) (hf : footprint P ≤ share p L) :
    capacity (n+n) p (share p L) ≤ space n p b L := by
  have hh := half hp L
  have hr : registers (n+n) p (share p L) ≤ registers n p L := by
    unfold footprint at hf
    unfold registers
    rw [Nat.mul_add] at hf ⊢
    omega
  have hw : address (n+n) p (share p L) ≤ address n p L := Nat.clog_mono_right 2 hr
  apply Nat.mul_le_mul (Nat.succ_le_succ (show share p L ≤ L by omega))
  unfold StoredSource.width stride
  omega

theorem size_eq (a : Fin n) (P : Program (n+n) p) (hp : 3 ≤ p)
    (hf : footprint P ≤ share p L) (hk : (StoredPad.reduce a P).k+1 ≤ L) :
    let B := bits L
    measure B (start n p P.k) p =
      ((StoredPad.reduce a P).k+1,p*(2*B*B+B)) := by
  have hn : 0 < n+n := by have := a.isLt; omega
  have he := Nat.le_mul_of_pos_right (2+p) hn
  have hh := half hp L
  have h : p ≤ L := by unfold footprint at hf; omega
  rw [scratch] at hk ⊢
  exact measure_eq (h.trans_lt (lt_two_pow _)) (hk.trans_lt (lt_two_pow _))

end DyadicRank.StoredTransit
