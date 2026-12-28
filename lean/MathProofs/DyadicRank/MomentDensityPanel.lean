import MathProofs.DyadicRank.MomentDensityWord
import MathProofs.DyadicRank.MomentLinkSend

/-! Overwrite the bank image by a column of component totals.
The second column needs exactly the same interval as the first. -/
noncomputable section
namespace DyadicRank.MomentDensity
open Batch (bits)
open MomentScatter (total collect collect_spec)
open MomentTrial (Stage Runs width)
open MomentWire (answerBits)
open Route (Input)
variable {n M p : ℕ}

def span (n : ℕ) := n*width n

theorem fits (n : ℕ) (hm : 1 ≤ M) (hp : 0 < p) : span n ≤ answerBits n M p := by
  let b := Cache.Slots.Deferred.Direct.outputBits n M p
  have h : 2*bits n ≤ b+1 := MomentLink.fields_fit n p hm
  have hw : width n ≤ 3*(b+1) := by unfold width MomentTicket.width; omega
  calc
    _ ≤ n*(3*(b+1)) := Nat.mul_le_mul_left _ hw
    _ = 3*n*(b+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : 3 ≤ 2+p))

def panel (g : Fin n → Fin n) (v : Fin n → ℕ) : Stage (Fin n → ℕ) := fun s =>
  let a := collect (width n) g v
  let b := MomentPeel.transfer a.1 s
  ((fun i => (b.1 i).val),b.2.1,a.2+b.2.2)

theorem panel_spec (g : Fin n → Fin n) (v : Fin n → ℕ) (hm : 1 ≤ M) (hp : 0 < p)
    (hv : (∑ x, v x) < 2^width n) :
    Runs (answerBits n M p) (panel g v) (total g v) (7*span n) := by
  intro s hs
  have ht := fits n hm hp
  obtain ⟨ha,hc⟩ := collect_spec (width n) g v hv
  obtain ⟨he,hk,hb⟩ := MomentPeel.transfer_spec (collect (width n) g v).1 (s := s) (ht.trans hs)
  refine ⟨?_,⟨hk.size,fun i hi => hk.tail i (ht.trans hi)⟩,?_⟩
  · funext i
    simp only [panel,he,ha]
  · simp only [panel,hc,hb,span]
    omega

theorem deliver (N : Input n) (p : ℕ) (hm : 1 ≤ M) :
    Runs (answerBits n M p) (MomentLink.deliver N) (MomentLink.name N) (6*MomentLink.width n) := by
  intro s hs
  have ht := MomentLink.fits n p hm
  obtain ⟨he,hk,hc⟩ := MomentLink.deliver_spec N (s := s) (ht.trans hs)
  exact ⟨he,⟨hk.size,fun i hi => hk.tail i (ht.trans hi)⟩,hc.le⟩

end DyadicRank.MomentDensity
