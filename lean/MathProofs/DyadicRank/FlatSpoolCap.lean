import MathProofs.DyadicRank.FlatSpoolGuard

/-! The worst step price is uniform through the first refusal.
A failed command pays no movement, provision or release fee. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
open Arena (Word narrow)
open Slab (Bank)
open Online (State)
variable {v : State} {t : Demand} {B : ℕ}

def stepPrice (B : ℕ) := price B*(7*B)+4*B

theorem scans_le (h : Valid v t) (hb : v.data.size ≤ B) : scans (view v) ≤ stepPrice B := by
  obtain ⟨m,c,b⟩ := v
  change ∃ a : Pool m c, Image 0 a b ∧ Matches a t at h
  obtain ⟨a,f,g⟩ := h
  change b.size ≤ B at hb
  have hc := at_price (add_cost (vacancy_spec c b m 0).2 (total_spec c b m).2) hb
  have he : (findGap 0 c b m 0).2 + (tally 0 c b m).2 = a.scanCost :=
    congrArg Plan.probes (survey_eq f g 0)
  rw [he] at hc
  have hl := scan_le a
  have hs := f.space
  unfold stop base at hs
  exact hc.trans ((Nat.mul_le_mul_left (price B) (show a.scanCost ≤ 7*B by omega)).trans
    (Nat.le_add_right _ _))

theorem action_le (h : Valid v t) (hb : v.data.size ≤ B) {op : Op}
    (ho : positive [op]) (hz : span (edit v op).1.2 ≤ B) :
    (action (view v) op).1.2 = view (edit v op).1.2 ∧
      (action (view v) op).2 ≤ stepPrice B := by
  obtain ⟨_,he,hc⟩ := action_spec v op hb hz
  obtain ⟨_,_,_,_,_,hp,hu⟩ := h.edit_spec op ho
  have hg : (edit v op).2.1 ≤ 7*B := by
    unfold span stop base at hz
    unfold rate editLimit stop base at hp
    omega
  refine ⟨he,hc.trans (Nat.add_le_add (Nat.mul_le_mul_left _ hg) ?_)⟩
  omega

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
