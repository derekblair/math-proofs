import HasseEdgeTailChecks
import HasseEdgeInspections

/-! Reassemble the nonlinear inspections in the four absolute clocks.
Only the bit counts on normalized, strictly positive polynomial tails
remain. No determinant, orientation or sign test occurs inside a tail. -/
namespace HasseCounting.Stack
open Minor Minor.Residue
set_option maxHeartbeats 2000000

namespace Minor.Tails

def totalJobs (f : Job → ℕ) :=
  ∑ b ∈ Finset.range 256, ((singleCodes b).map fun x => f (job x)).sum

theorem total_blocks (B : ℕ) : totalJobs (fun j => j.blocks B) = totalJobs Job.count := by
  refine Finset.sum_congr rfl fun b hb => ?_
  have h := (Bool.and_eq_true_iff.mp (codes_valid b hb)).2
  exact congrArg List.sum (List.map_congr_left fun x hx =>
    blocks_eq (List.all_eq_true.mp h x hx) B)

private theorem pairs (xs : List ℤ) (ok : xs.all Dyadic.valid = true) :
    (xs.map (fun x => Dyadic.price x + Dyadic.price (-x))).sum +
      (xs.map (fun x => Dyadic.fast (Dyadic.decode x))).sum = xs.length * 19498795974 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.all_cons, Bool.and_eq_true] at ok
    have term := Dyadic.code_pair x ok.1
    have rest := ih ok.2
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

private theorem singles (xs : List ℤ) (ok : xs.all (fun x => fits x (job x)) = true) :
    (xs.map Dyadic.price).sum =
      (xs.map early).sum + (xs.map fun x => (job x).count).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.all_cons, Bool.and_eq_true] at ok
    simp only [List.map_cons, List.sum_cons, single_price x ok.1, ih ok.2]
    omega

private theorem lengths (xs : List ℤ) (ok : xs.all (fun x => fits x (job x)) = true) :
    (xs.map (fun x => (job x).size)).sum + (xs.map (fun x => (job x).first-2)).sum =
      xs.length * 60555267 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.all_cons, Bool.and_eq_true] at ok
    have rest := ih ok.2
    have bounds := ok.1
    simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at bounds
    have one : (job x).size + ((job x).first-2) = 60555267 := by unfold Job.size; omega
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem tail_size : totalJobs Job.size = 612032081495 := by
  have sum : totalJobs Job.size + (∑ b ∈ Finset.range 256, Tails.metric b 3) =
      (∑ b ∈ Finset.range 256, Tails.metric b 2) * 60555267 := by
    rw [totalJobs, ← Finset.sum_add_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b hb =>
      lengths (singleCodes b) (Bool.and_eq_true_iff.mp (codes_valid b hb)).2
  rw [tail_totals.2.2.1, tail_totals.2.2.2.1] at sum
  omega

def pairPrice (b : ℕ) := ((pairedCodes b).map
  (fun x => Dyadic.price x + Dyadic.price (-x))).sum

theorem pair_total : (∑ b ∈ Finset.range 256, pairPrice b) = 149623119670333 := by
  have sum : (∑ b ∈ Finset.range 256, pairPrice b) + (∑ b ∈ Finset.range 256, Tails.metric b 1) =
      (∑ b ∈ Finset.range 256, Tails.metric b 0) * 19498795974 := by
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b hb =>
      pairs (pairedCodes b) (Bool.and_eq_true_iff.mp (codes_valid b hb)).1
  rw [tail_totals.1, tail_totals.2.1] at sum
  omega

theorem split_remainder :
    edgeRemainder = 149623119873982 + totalJobs Job.count := by
  have term (b : ℕ) (hb : b ∈ Finset.range 256) :
      batch (fun x => if Affine.selected x then 0 else Dyadic.price x) b =
        pairPrice b + (Tails.metric b 4 + ((singleCodes b).map fun x => (job x).count).sum) := by
    rewrite [batch_split, singles _ (Bool.and_eq_true_iff.mp (codes_valid b hb)).2]; rfl
  change (∑ b ∈ Finset.range 256,
    batch (fun x => if Affine.selected x then 0 else Dyadic.price x) b) = _
  rewrite [Finset.sum_congr rfl term, Finset.sum_add_distrib, Finset.sum_add_distrib,
    pair_total, tail_totals.2.2.2.2, ← Nat.add_assoc]; rfl

end Minor.Tails

theorem edge_remainder_blocks (B : ℕ) :
    edgeRemainder = 149623119873982 + Tails.totalJobs (fun j => j.blocks B) := by
  rw [Tails.total_blocks, Tails.split_remainder]

theorem edge_remainder_iff :
    edgeRemainder = 186901709434827 ↔
    Tails.totalJobs Tails.Job.count = 37278589560845 := by
  rw [Tails.split_remainder]
  omega

end HasseCounting.Stack
