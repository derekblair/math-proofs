import HasseEdgeSparseRows
import HasseEdgeCertificates

/-! Recover the short-width inspection cost on the common interval
2 through 60,555,268 for each of the eight selected groups. The extra
cost beyond the unpaired bit certificate comes from opposite pairs
and any initial exceptions. All table indices refer to the same batch. -/
namespace HasseCounting.Stack.Minor.Sparse
open Residue Tails
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

private def extra (b : ℕ) :=
  Tails.sample b 0 * 19498795974 - Tails.sample b 1 + Tails.sample b 4

private theorem cost (b : ℕ) (row : Tails.checkRow b = true)
    (nonlinear : (batchCodes b).all (fun x => !Affine.selected x) = true) :
    Residue.batch Dyadic.price b =
      extra b + ((singleCodes b).map fun x => (job x).count).sum := by
  obtain ⟨valid, data⟩ := Bool.and_eq_true_iff.mp row
  obtain ⟨pairs, singles⟩ := Bool.and_eq_true_iff.mp valid
  have column (j : ℕ) (hj : j < 6) : Tails.metric b j = Tails.sample b j :=
    of_decide_eq_true (List.all_eq_true.mp data j (List.mem_range.mpr hj))
  have unselected : Residue.batch Dyadic.price b =
      Residue.batch (fun x => if Affine.selected x then 0 else Dyadic.price x) b := by
    refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
    have h := List.all_eq_true.mp nonlinear x hx
    simp at h
    simp [h]
  have both : ((pairedCodes b).map (fun x => Dyadic.price x + Dyadic.price (-x))).sum +
      Tails.metric b 1 = Tails.metric b 0 * 19498795974 := by
    rw [Tails.metric, Tails.metric, ← List.sum_map_add]
    have eq : (pairedCodes b).map (fun x =>
        (Dyadic.price x + Dyadic.price (-x)) + Dyadic.fast (Dyadic.decode x)) =
        (pairedCodes b).map (fun _ => 19498795974) :=
      List.map_congr_left fun x hx => Dyadic.code_pair x (List.all_eq_true.mp pairs x hx)
    rw [eq, List.map_const', List.sum_replicate, smul_eq_mul]
  have single : ((singleCodes b).map Dyadic.price).sum =
      Tails.metric b 4 + ((singleCodes b).map fun x => (job x).count).sum := by
    rw [Tails.metric, ← List.sum_map_add]
    exact congrArg List.sum (List.map_congr_left fun x hx =>
      single_price x (List.all_eq_true.mp singles x hx))
  rw [unselected, batch_split, single, extra, ← column 0 (by decide), ← column 1 (by decide),
    ← column 4 (by decide), ← both, Nat.add_sub_cancel, Nat.add_assoc]

/-- The actual costs, summed over both signs and every visit in four batches. -/
def charge (b : ℕ) := ∑ i ∈ Finset.range 4, Residue.batch Dyadic.price (b+i)

def overhead (b : ℕ) := ((List.range 4).map fun i => extra (b+i)).sum

theorem charge_eq (g : Fin 8) {p : ℕ} (bits : Span (first g) 4 p) :
    charge (first g) = overhead (first g) + p := by
  have row (i : ℕ) (hi : i ∈ Finset.range 4) :=
    (checked g ⟨i, Finset.mem_range.mp hi⟩).2
  rw [charge, Finset.sum_congr rfl (fun i hi => cost (first g+i) (row i hi).1 (row i hi).2),
    Finset.sum_add_distrib]
  unfold Span at bits
  rw [bits, overhead, sum_range_list]

end HasseCounting.Stack.Minor.Sparse
