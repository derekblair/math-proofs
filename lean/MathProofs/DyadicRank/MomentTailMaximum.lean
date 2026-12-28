import MathProofs.DyadicRank.MomentTailRemainder

/-! The excess beyond the pooled allowance is largest on the
complete loopless host. First keep the outgoing degree cap as a
free parameter, using both bounds it places on the walk count. -/
noncomputable section
namespace DyadicRank.MomentTail
open Cache.Slots.Deferred.Direct
open Finset Route Sieve.Pinned
open MomentGrid (rankScale)
variable {n d : ℕ}

theorem by_degree (N : Input n) (h : ∀ x, (N x).toFinset.card ≤ d) :
    walks N ≤ arcCount N*d ∧ arcCount N ≤ n*d := by
  constructor
  · calc
      walks N ≤ ∑ x, (pinDegrees N).inCount x * d := by
        unfold walks
        exact sum_le_sum fun x _ => Nat.mul_le_mul_left _ (h x)
      _ = _ := by rw [← Finset.sum_mul,arcCount_in]
  · calc
      arcCount N ≤ ∑ _x : Fin n, d := sum_le_sum fun x _ => h x
      _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul]

theorem overrun_degree (N : Input n) (r p : ℕ) (h : ∀ x, (N x).toFinset.card ≤ d) :
    overrun N r p ≤ n*(d^2 - (2*d*r + rankScale r p)) := by
  obtain ⟨hw,ha⟩ := by_degree N h
  have ht : walks N ≤ 2*Arena.entries N*r + n*(d*(d-2*r)) := by
    calc
      _ ≤ arcCount N*(2*r+(d-2*r)) := hw.trans (Nat.mul_le_mul_left _ (by omega))
      _ = 2*arcCount N*r + arcCount N*(d-2*r) := by ring
      _ ≤ 2*Arena.entries N*r + n*d*(d-2*r) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (arcCount_le N)))
          (Nat.mul_le_mul_right _ ha)
      _ = _ := by rw [Nat.mul_assoc n]
  have he : d^2 - (2*d*r + rankScale r p) = d*(d-2*r) - rankScale r p := by
    rw [Nat.mul_sub,sq,show d*(2*r) = 2*d*r by ring]
    omega
  unfold overrun window
  rw [he,Nat.mul_sub]
  omega

theorem overrun_order (N : Input n) (hn : ∀ x, x ∉ N x) (r p : ℕ) :
    overrun N r p ≤ n*((n-1)^2 - (2*(n-1)*r + rankScale r p)) := by
  apply overrun_degree
  intro x
  have h := card_le_univ (insert x (N x).toFinset)
  have hx : x ∉ (N x).toFinset := fun he => hn x (List.mem_toFinset.mp he)
  rw [card_insert_of_notMem hx,Fintype.card_fin] at h
  omega

end DyadicRank.MomentTail
