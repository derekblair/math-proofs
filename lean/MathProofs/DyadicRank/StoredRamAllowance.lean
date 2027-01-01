import MathProofs.DyadicRank.StoredRamAffine

/-! Use the raw input allowance as well as the vertex allowance.
A large concentration at a single vertex is permitted. -/
noncomputable section
namespace DyadicRank.StoredRam
open Finset
open MomentGrid (rankScale)
open MomentLocal (quota)
open StoredDag (pairs load sets mass)
open Sieve.Pinned (eligible)
open Tape.Formula (factor)
variable {n p Q r : ℕ} {N : Fin n → List (Fin n)}

def incidences (N : Fin n → List (Fin n)) (p : ℕ) := ∑ x, (pairs N p x+load N p x)

theorem budget_le (h : incidences N p < Q) :
    StoredDag.budget N p ≤ Q*(3+factor p 2) := by
  rw [incidences,sum_add_distrib,StoredDag.pairs_eq] at h
  have hk : (sets N p).card ≤ (eligible N p).card := card_image_le
  have hm : mass N p ≤ Q := by rw [StoredDag.mass_eq]; omega
  have ha : 3+(eligible N p).card*3 ≤ Q*3 := by omega
  rw [StoredDag.budget,Nat.mul_add Q 3]
  exact Nat.add_le_add ha (Nat.mul_le_mul_right _ hm)

def excess (N : Fin n → List (Fin n)) (r p : ℕ) :=
  ∑ x, (pairs N p x+load N p x-(N x).length*r)

theorem incidences_lt (hr : 1 ≤ r) (hp : 3 ≤ p) (h : excess N r p ≤ n*rankScale r p) :
    incidences N p < quota n (Arena.entries N) r p := by
  have ht := MomentGrid.scale_pos hr hp
  have he : incidences N p ≤ Arena.entries N*r+excess N r p := by
    rw [incidences,Arena.entries,sum_mul,excess,← sum_add_distrib]
    exact sum_le_sum fun x _ => by omega
  rw [quota,Nat.succ_mul]
  omega

theorem excess_le (h : ∀ x, pairs N p x+load N p x ≤ (N x).length*r+rankScale r p) :
    excess N r p ≤ n*rankScale r p := by
  have he : excess N r p ≤ ∑ _x : Fin n, rankScale r p := by
    apply sum_le_sum
    intro x _
    have hx := h x
    omega
  simpa only [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] using he

end DyadicRank.StoredRam
