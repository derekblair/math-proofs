import MathProofs.DyadicRank.MomentDuoRestrict
import MathProofs.DyadicRank.MomentIslandFilterMixed
import MathProofs.DyadicRank.MomentTicketMixed

/-! Restriction cannot increase either local dictionary, including
the mixed diagonal choice on a directed support. The labels may
change their names. Only the induced equalities are used. -/
noncomputable section
namespace DyadicRank.MomentDuo
open Finset
open MomentIsland (part Closed mixed_part closed_aug)
open MomentTwin (canonical canonical_valid canonical_left canonical_right augment mixed)
open MomentFusion (plan)
open MomentTicket (incoming local_image_le)
open Route (Input)
open Sieve.Pinned (sources)
variable {n : ℕ} {N : Input n} {f : Fin n → Bool}

theorem image_le {S T : Finset (Fin n)} (h : S ⊆ T) (g : Fin n → Fin n) :
    (S.image g).card ≤ (T.image g).card := by
  refine card_le_card ?_
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact mem_image_of_mem g (h hx)

theorem local_counts (hc : Closed N f) (b : Bool) (a : Fin n) :
    (incoming (plan (part N f b)) (part N f b) a).card ≤ (incoming (plan N) N a).card ∧
    (MomentTicket.outgoing (plan (part N f b)) (part N f b) a).card ≤ (MomentTicket.outgoing (plan N) N a).card := by
  let A := augment N (mixed N)
  let B := augment (part N f b) (mixed (part N f b))
  have hv : (canonical A).Valid B := by
    unfold B
    rw [mixed_part hc b]
    exact restrict_valid (closed_aug hc _) b (canonical_valid A)
  have hl (x : Fin n) : (canonical B).left x = (canonical B).left ((canonical A).left x) :=
    (canonical_left B x _).mpr (hv.1 x)
  have hr (x : Fin n) : (canonical B).right x = (canonical B).right ((canonical A).right x) :=
    (canonical_right B x _).mpr (hv.2 x)
  refine ⟨(local_image_le (sources (part N f b) a) _ _ hl).trans ?_,
    (local_image_le (part N f b a).toFinset _ _ hr).trans ?_⟩
  · exact image_le (sources_le N f b a) (canonical A).left
  · exact image_le (targets_le N f b a) (canonical A).right

theorem records_le (hc : Closed N f) (b : Bool) :
    MomentFive.records (part N f b) ≤ MomentFive.records N := by
  unfold MomentFive.records MomentTicket.issues
  refine sum_le_sum fun a _ => ?_
  obtain ⟨hl,hr⟩ := local_counts hc b a
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul hl hr)
    (Nat.mul_le_mul (card_le_card (sources_le N f b a)) hr))
    (Nat.mul_le_mul (card_le_card (targets_le N f b a)) hl)

end DyadicRank.MomentDuo
