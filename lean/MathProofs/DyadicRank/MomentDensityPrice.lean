import MathProofs.DyadicRank.MomentDensityRoute
import MathProofs.DyadicRank.MomentPeelPrice

/-! The only factor growing with the number of thresholds is
on the scans and word tests. The solver rate is paid once. -/
noncomputable section
namespace DyadicRank.MomentDensity
open Batch (bits)
open MomentTrial (base survey width)
open MomentWire (answerBits)
open Route (Input)
variable {n : ℕ}

def linkRate (h : ℕ) := 16*(Cache.Slots.transfer h h+h+2)

def checks (h p : ℕ) :=
  (h+1)*(columns h + MomentPeel.visits h p + 4*MomentTicket.width h + linkRate h)

/-- Charge the bank operations, one additional label survey, the
logical indexing of the two counters and every threshold test. -/
def setup (N : Input n) (M p : ℕ) :=
  (MomentLink.store N).2.2 + (base N + (MomentLink.store N).2.1)*linkRate (bits n) +
    (survey N M p + base N*checks (bits n) p)

def setupRate (h u p : ℕ) :=
  2*h + (1+h)*linkRate h + (MomentScout.rate h u p + checks h p)

theorem setup_le (N : Input n) (M p : ℕ) :
    setup N M p ≤ base N*setupRate (bits n) (bits M) p := by
  obtain ⟨_,hx,hc⟩ := MomentLink.store_spec N
  have hm : (MomentLink.store N).2.1 ≤ base N * bits n := by
    rw [hx]
    exact (MomentLink.moves_le N).trans (Nat.mul_le_mul_right _ (by unfold base; omega))
  have ht : base N + (MomentLink.store N).2.1 ≤ base N*(1+bits n) := by
    rw [Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add_left hm _
  rw [setup,setupRate,Nat.mul_add (base N),Nat.mul_add (base N),
    Nat.mul_add (base N) (MomentScout.rate _ _ _),← Nat.mul_assoc (base N) (1+bits n)]
  exact Nat.add_le_add (Nat.add_le_add (hc.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))
    (Nat.mul_le_mul_right _ ht)) le_rfl

def scanRate (h u p : ℕ) :=
  let r := MomentScout.rate h u p
  6*(4*h) + (7*MomentTicket.width h + (7*MomentTicket.width h +
    (r + (h+1)*(6+2*r+MomentTicket.width h))))

theorem traffic_le (N : Input n) (M p : ℕ) :
    traffic N M p ≤ base N*scanRate (bits n) (bits M) p := by
  let r := MomentScout.rate (bits n) (bits M) p
  let B := base N
  have hn : n ≤ B := by unfold B base; omega
  have hp : 1 ≤ B := by unfold B base; omega
  have hx : span n ≤ B*width n := Nat.mul_le_mul_right _ hn
  have hl : MomentLink.width n ≤ B*(4*bits n) := Nat.mul_le_mul_right _ hn
  have ho : MomentTrial.one N M p ≤ B*(6+2*r+width n) := by
    unfold MomentTrial.one
    rw [Nat.add_zero]
    exact (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 hn) (le_refl (2*survey N M p)))
      (Nat.le_mul_of_pos_left (width n) hp)).trans_eq (by unfold survey B r; ring)
  refine (Nat.add_le_add (Nat.mul_le_mul_left 6 hl) (Nat.add_le_add (Nat.mul_le_mul_left 7 hx)
    (Nat.add_le_add (Nat.mul_le_mul_left 7 hx) (Nat.add_le_add_left
      (Nat.mul_le_mul_left (bits n+1) ho) (survey N M p))))).trans_eq ?_
  unfold scanRate survey B r width
  ring

def fixed (N : Input n) (M p : ℕ) :=
  (3*answerBits n M p+1) + setup N M p + traffic N M p

def firstRate (h u p : ℕ) :=
  (3*MomentLocal.ioRate h u p+1) + setupRate h u p + scanRate h u p

theorem fixed_le (N : Input n) (M p : ℕ) :
    fixed N M p ≤ base N*firstRate (bits n) (bits M) p := by
  have hn : n+1 ≤ base N := Nat.le_add_right _ _
  have ht : answerBits n M p ≤ base N*MomentLocal.ioRate (bits n) (bits M) p :=
    (le_max_right _ _).trans ((MomentWire.port_le n M p).trans (MomentLocal.io_le hn _ _ _))
  rw [fixed,firstRate,Nat.mul_add (base N),Nat.mul_add (base N)]
  exact Nat.add_le_add (Nat.add_le_add
    ((Nat.add_le_add (Nat.mul_le_mul_left 3 ht) (show 1 ≤ base N by omega)).trans_eq (by ring))
    (setup_le N M p)) (traffic_le N M p)

end DyadicRank.MomentDensity
