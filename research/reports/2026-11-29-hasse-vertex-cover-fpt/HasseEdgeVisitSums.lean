import HasseEdgeResidues
import HasseEdgeBits
import HasseEdgeFixedMasks

/-! Sum any function of the signed determinant over the actual visits.
Group four consecutive column masks and all 64 choices of rows. This
lets the sign counts and inspection costs share the same determinants. -/
namespace HasseCounting.Stack.Minor.Residue
open Odometer
set_option maxHeartbeats 1800000

def batchCodes (b : ℕ) :=
  (List.range 4).flatMap fun p => (List.range 64).flatMap fun q =>
    codes (unrank 2 10 (4*b+p) ++ unrank 2 6 q)

def batch (f : ℤ → ℕ) (b : ℕ) := ((batchCodes b).map f).sum

def total (f : ℤ → ℕ) := ∑ b ∈ Finset.range 256, batch f b

private theorem flat_sum (xs : List ℕ) (g : ℕ → List ℤ) (f : ℤ → ℕ) :
    ((xs.flatMap g).map f).sum = (xs.map fun i => ((g i).map f).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

private theorem four (f : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ Finset.range (4*n), f i) =
      ∑ b ∈ Finset.range n, ∑ p ∈ Finset.range 4, f (4*b+p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    conv_rhs => rw [Finset.sum_range_succ]
    rw [Nat.mul_succ, Finset.sum_range_add, ih]

theorem edge_total {t : ℕ} (ht : t ≤ 60555271) (f : ℤ → ℕ) :
    edgeVisits t f = total (fun x => f (recover t x)) := by
  let price (w : List ℕ) := ((codes w).map fun x => f (recover t x)).sum
  have mask (w : List ℕ) :
      ((roundValues (Grid.pt (Grid.acceptZ 2) Grid.powerZ t) 10 6 w).map f).sum = price w := by
    rw [← recover_codes ht w, List.map_map] <;> rfl
  simp only [edgeVisits, visitsSum, mask]
  change (∑ j ∈ Finset.range (2^16), price (unrank 2 16 (2^16-1-j))) = _
  rw [Finset.sum_range_reflect (fun j => price (unrank 2 16 j)) (2^16), Fixed.mask_sum,
    show (1024:ℕ) = 4*256 by decide, four]
  simp only [total, batch, batchCodes, flat_sum, sum_range_list, price]

private theorem interchange (xs : List ℤ) (g : ℕ → ℤ → ℕ) (k : ℕ) :
    (∑ i ∈ Finset.range k, (xs.map (g i)).sum) =
      (xs.map fun x => ∑ i ∈ Finset.range k, g i x).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

theorem total_sum (k : ℕ) (g : ℕ → ℤ → ℕ) :
    (∑ i ∈ Finset.range k, total (g i)) = total (fun x => ∑ i ∈ Finset.range k, g i x) := by
  unfold total batch
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => interchange (batchCodes b) g k

theorem total_add (f g : ℤ → ℕ) : total (fun x => f x + g x) = total f + total g := by
  have add (xs : List ℤ) :
      (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      omega
  simp only [total, batch, add, Finset.sum_add_distrib]

/-- One sum over the codes for the first k grid points. -/
theorem prefix_total {k : ℕ} (hk : k ≤ 60555271) (f : ℤ → ℕ) :
    (∑ i ∈ Finset.range k, edgeVisits (i+1) f) =
      total (fun x => ((List.range k).map fun i => f (recover (i+1) x)).sum) := by
  have step (i : ℕ) (hi : i ∈ Finset.range k) :=
    edge_total (t := i+1) (le_trans (Finset.mem_range.mp hi) hk) f
  rw [Finset.sum_congr rfl step]
  simp only [sum_range_list]
  exact total_sum k (fun i x => f (recover (i+1) x))

theorem short_total {t : ℕ} (ht : t ≤ 60555271) :
    edgeVisits t (inspection 320) = total (fun x => fastInspection 320 (recover t x)) := by
  rw [← edge_total ht (fastInspection 320)]
  unfold edgeVisits visitsSum
  refine Finset.sum_congr rfl fun j _ => ?_
  refine congrArg (fun xs : List ℕ => xs.sum) ?_
  refine List.map_congr_left fun x hx => ?_
  obtain ⟨lo, hi⟩ := edge_word_range ht _ x hx
  rw [fastInspection_eq, inspection_compact lo hi]

end HasseCounting.Stack.Minor.Residue
