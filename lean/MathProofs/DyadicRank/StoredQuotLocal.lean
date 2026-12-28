import MathProofs.DyadicRank.StoredQuotAdmission

/-! Occupied labels matter only around one middle vertex. The
smaller side can vary from vertex to vertex. Charge the product
to the other side in the incidence budget. -/
namespace DyadicRank.StoredQuot
open Finset
open Cache.Slots.Deferred.Direct (arcCount arcCount_in arcCount_le)
open Route (Input)
open MomentGrid (rankScale)
open MomentLocal (quota)
open Sieve.Pinned (sources)
variable {n p r : ℕ} {N : Input n}

def incomingLabels (N : Input n) (a : Fin n) :=
  (sources N a ∩ (reps (labels N).left).toFinset).card

def outgoingLabels (N : Input n) (a : Fin n) :=
  ((N a).toFinset ∩ (reps (labels N).right).toFinset).card

theorem sparse_side (hr : 1 ≤ r) (hp : 3 ≤ p)
    (h : ∀ a, incomingLabels N a ≤ r ∨ outgoingLabels N a ≤ r) :
    capacity N ≤ 2*quota n (Arena.entries N) r p := by
  let e := Arena.entries N
  obtain ⟨hn,he⟩ := MomentLocal.quota_base n e hr hp
  have hi : (∑ a, (sources N a).card) ≤ e := (arcCount_in N).trans_le (arcCount_le N)
  have ho : (∑ a, (N a).toFinset.card) ≤ e := arcCount_le N
  have hb (a : Fin n) : incomingLabels N a * outgoingLabels N a ≤
      ((sources N a).card + (N a).toFinset.card)*r := by
    have hi' : incomingLabels N a ≤ (sources N a).card := card_le_card inter_subset_left
    have ho' : outgoingLabels N a ≤ (N a).toFinset.card := card_le_card inter_subset_left
    rcases h a with hl | ht
    · rw [Nat.mul_comm (incomingLabels N a)]
      exact Nat.mul_le_mul (ho'.trans (Nat.le_add_left _ _)) hl
    · exact Nat.mul_le_mul (hi'.trans (Nat.le_add_right _ _)) ht
  have hm : count N (labels N) ≤ (e+e)*r := by
    rw [count_eq]
    refine (sum_le_sum (s := univ) fun a _ => hb a).trans ?_
    rw [← sum_mul,sum_add_distrib]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add hi ho)
  rw [capacity,two_mul]
  refine max_le ((max_le hn he).trans (Nat.le_add_right _ _)) ?_
  rw [Nat.add_mul] at hm
  exact hm.trans (Nat.add_le_add (Nat.le_add_right _ _) (Nat.le_add_right _ _))

theorem local_products (hr : 1 ≤ r) (hp : 3 ≤ p)
    (h : ∀ a, incomingLabels N a * outgoingLabels N a ≤ rankScale r p) :
    capacity N ≤ quota n (Arena.entries N) r p := by
  rw [within hr hp,count_eq]
  have hs := sum_le_sum (s := univ) fun a _ => h a
  rw [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at hs
  exact hs.trans ((Nat.mul_le_mul_right _ (Nat.le_succ n)).trans (Nat.le_add_left _ _))

end DyadicRank.StoredQuot
