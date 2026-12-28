import MathProofs.DyadicRank.StoredDagProfile
import MathProofs.DyadicRank.MomentLocalRank

/-! Two different incidence counts. Charge each eligible pair to
its source but charge a middle vertex only once per distinct set
containing it, regardless of how many pairs use that set. -/
noncomputable section
namespace DyadicRank.StoredDag
open Finset
open MomentGrid (rankScale)
open MomentLocal (quota)
open Sieve.Pinned (eligible)
open Tape.Formula (factor)
variable {n p r : ℕ} {N : Fin n → List (Fin n)}

def pairs (N : Fin n → List (Fin n)) (p : ℕ) (x : Fin n) :=
  ((eligible N p).filter (fun t => t.1 = x)).card

def load (N : Fin n → List (Fin n)) (p : ℕ) (x : Fin n) :=
  ((sets N p).filter fun s => x ∈ s).card

theorem pairs_eq (N : Fin n → List (Fin n)) (p : ℕ) :
    (∑ x, pairs N p x) = (eligible N p).card := by
  have h : ∀ t ∈ eligible N p, Prod.fst t ∈ (univ : Finset (Fin n)) := fun _ _ => mem_univ _
  simpa only [pairs,sum_const,Nat.nsmul_eq_mul,mul_one] using
    sum_fiberwise_of_maps_to h (fun _ => (1 : ℕ))

theorem mass_eq (N : Fin n → List (Fin n)) (p : ℕ) :
    mass N p = (∑ x, load N p x)+(sets N p).card := by
  have he (x : Fin n) : load N p x = ∑ s ∈ sets N p, if x ∈ s then (1:ℕ) else 0 := by
    rw [load,← sum_filter,sum_const,Nat.nsmul_eq_mul,mul_one]
  simp only [mass,he,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,mul_one]
  rw [sum_comm (s := univ) (t := sets N p)]
  simp [← sum_filter,filter_mem_eq_inter]

theorem local_budget (hr : 1 ≤ r) (hp : 3 ≤ p)
    (h : ∀ x, pairs N p x + load N p x ≤ rankScale r p) :
    budget N p ≤ quota n (Arena.entries N) r p * (3 + factor p 2) := by
  let Q := quota n (Arena.entries N) r p
  have he := sum_le_sum (s := univ) (fun x _ => h x)
  rw [sum_add_distrib,pairs_eq,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at he
  have hk : (sets N p).card ≤ (eligible N p).card := card_image_le
  have hu : n*rankScale r p+1 ≤ Q := by
    have ht := MomentGrid.scale_pos hr hp
    unfold Q quota
    rw [Nat.succ_mul n]
    omega
  have hm : mass N p ≤ Q := by rw [mass_eq]; omega
  have ha : 3+(eligible N p).card*3 ≤ Q*3 := by omega
  rw [budget,Nat.mul_add (quota _ _ _ _) 3]
  exact Nat.add_le_add ha (Nat.mul_le_mul_right _ hm)

end DyadicRank.StoredDag
