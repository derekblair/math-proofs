import MathProofs.DyadicRank.MomentTicket

/-! Charge each distinct pair of a job and vertex to a single
issue. One further cell per job fits the same bound. The local
cap controls both orientation sums even on repeated raw lists. -/
noncomputable section
namespace DyadicRank.MomentTicket
open Finset
open Cache.Slots.Deferred.Direct (arcCount arcCount_in arcCount_le)
open MomentTwin (Plan)
open Route (Input)
open Sieve.Pinned (sources walks)
variable {n r : ℕ} {P : Plan n} {N : Input n}

theorem tickets_le (P : Plan n) (N : Input n) :
    (tickets P N).card ≤ issues P N := by
  refine le_trans card_biUnion_le ?_
  unfold issues
  refine sum_le_sum fun a _ => ?_
  let L := incoming P N a
  let R := outgoing P N a
  calc
    (batch P N a).card ≤ (L ×ˢ R).card + (sources N a ×ˢ R).card +
        (L ×ˢ (N a).toFinset).card := by
      dsimp only [batch]
      refine (card_union_le _ _).trans (Nat.add_le_add ?_ card_image_le)
      exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
    _ = _ := by rw [card_product,card_product,card_product,Nat.mul_comm L.card (N a).toFinset.card]

theorem volume_issues (P : Plan n) (N : Input n) :
    volume P N ≤ 2*issues P N := by
  have hs : (∑ t ∈ jobs P N, (support P N t).card) ≤ (tickets P N).card := by
    rw [card_eq_sum_card_image (fun z : Ticket n => z.1)]
    exact sum_le_sum fun _ _ => card_image_le
  have hj : (jobs P N).card ≤ (tickets P N).card := card_image_le
  have ht := tickets_le P N
  rw [volume,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,Nat.mul_one]
  omega

theorem issues_le (h : Cap P N r) :
    issues P N ≤ 3*Arena.entries N*r := by
  have hi : (∑ a, (sources N a).card) = arcCount N := arcCount_in N
  have ho : (∑ a, (N a).toFinset.card) = arcCount N := rfl
  calc
    _ ≤ ∑ a, ((sources N a).card*r + (sources N a).card*r + (N a).toFinset.card*r) := by
      unfold issues
      refine sum_le_sum fun a _ => ?_
      obtain ⟨hl,hr⟩ := h a
      have hx : (incoming P N a).card ≤ (sources N a).card := card_image_le
      exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul hx hr)
        (Nat.mul_le_mul_left _ hr)) (Nat.mul_le_mul_left _ hl)
    _ = 3*arcCount N*r := by
      rw [sum_add_distrib,sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,hi,ho]
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (arcCount_le N))

theorem issues_walks (P : Plan n) (N : Input n) : issues P N ≤ 3*walks N := by
  rw [issues,walks,Finset.mul_sum]
  refine sum_le_sum fun a _ => ?_
  have hx : (incoming P N a).card ≤ (sources N a).card := card_image_le
  have hy : (outgoing P N a).card ≤ (N a).toFinset.card := card_image_le
  rw [Nat.mul_comm (N a).toFinset.card (incoming P N a).card]
  exact (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul hx hy)
    (Nat.mul_le_mul_left (sources N a).card hy))
      (Nat.mul_le_mul_right (N a).toFinset.card hx)).trans_eq (by ring)

theorem volume_le (h : Cap P N r) :
    volume P N ≤ 6*Arena.entries N*r :=
  (volume_issues P N).trans ((Nat.mul_le_mul_left 2 (issues_le h)).trans_eq (by ring))

theorem volume_walks (P : Plan n) (N : Input n) :
    volume P N ≤ 6*walks N :=
  (volume_issues P N).trans ((Nat.mul_le_mul_left 2 (issues_walks P N)).trans_eq (by ring))

end DyadicRank.MomentTicket
