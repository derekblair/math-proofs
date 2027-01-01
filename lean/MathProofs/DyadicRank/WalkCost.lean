import MathProofs.DyadicRank.WalkSchedule

/-! Exact schedule and a bound in terms of the raw input length and
the number of distinct walks. The threshold is a pattern parameter. -/
namespace DyadicRank.Sieve.Pinned.Discovery
open Finset
open Route (Input Panel height)
variable {n : ℕ}

theorem scan_cost (b : Panel n) (p : ℕ) (xs : List (Fin n)) :
    (scan b p xs).2 = 1+(xs.map fun x => (stage b p x).2).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [scan,ih,List.map_cons,List.sum_cons]
    omega

theorem discover_cost (N : Input n) (p : ℕ) :
    let b := host N p
    (discover N p).2 = b.2 + (1 + ∑ x, (stage b.1 p x).2) := by
  dsimp only [discover]
  rw [scan_cost,← List.sum_toFinset _ (List.nodup_finRange n),ids]

def touchedCount (b : Panel n) :=
  ∑ x, (group x (events b x)).touched.length

theorem touched_le (N : Input n) : touchedCount (prepare N).1 ≤ walks N := by
  rw [← events_total]
  exact sum_le_sum fun x _ => (group_indexed x _).2

def zeroFee (n : ℕ) := 1+n*2+n*n*(height n+5)

theorem discover_zero (N : Input n) : (discover N 0).2 = zeroFee n := by
  rw [discover_cost]
  simp only [host,stage,ite_true,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,
    zero_add,zeroFee]
  ring

private theorem sum_rates (a b c d : ℕ) (f g h : Fin n → ℕ) :
    (∑ x, (a + f x*b + g x*c + h x*d)) =
      n*a + (∑ x, f x)*b + (∑ x, g x)*c + (∑ x, h x)*d := by
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,
    Finset.sum_mul]

theorem discover_positive (N : Input n) {p : ℕ} (hp : 0 < p) :
    let b := prepare N
    (discover N p).2 = b.2 + 1 + n*(height n+6) +
      (∑ x, (keys b.1 x).length)*(height n+4) +
      walks N * walkRate n + touchedCount b.1 * testRate n p := by
  rw [discover_cost,← events_total]
  simp only [host,stage,ite_eq_right hp.ne',touchedCount,events]
  rw [sum_rates]
  simp only [add_assoc]

def limit (N : Input n) (p : ℕ) :=
  if p = 0 then zeroFee n else
    (n+rawCount N)*Route.step n + n*(height n+2) + 1 + n*(height n+6) +
      rawCount N*(height n+4) + walks N*walkRate n + walks N*testRate n p

theorem discover_le (N : Input n) (p : ℕ) : (discover N p).2 ≤ limit N p := by
  by_cases h : p = 0
  · subst p
    simpa only [limit,ite_true] using (discover_zero N).le
  rw [discover_positive N (Nat.pos_of_ne_zero h),limit,ite_eq_right h]
  refine Nat.add_le_add ?_ (Nat.mul_le_mul_right _ (touched_le N))
  apply Nat.add_le_add_right
  refine Nat.add_le_add ?_ (Nat.mul_le_mul_right _ (keys_bound N))
  exact Nat.add_le_add_right (Nat.add_le_add_right (prepare_cost N) _) _

/-- Output size in records for the pair plus one per middle image. -/
theorem discover_space (N : Input n) {p : ℕ} (hp : 0 < p) :
    let js := (discover N p).1
    js.length + (js.map fun j => j.2.length).sum ≤ 2*walks N := by
  have h := discover_spec N p
  have hv := volume_degree N hp
  rw [volume,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,mul_one] at hv
  dsimp only
  rw [h.count,h.image_count hp,add_comm]
  exact hv

end DyadicRank.Sieve.Pinned.Discovery
