import HasseEdgeSlices
import HasseEdgeCancellation

/-! Check three things separately: the polynomial list (including order
and repetitions), each proposed slice count, and the sum of those counts.
Only the small slice comparisons compute packed blocks. -/
namespace HasseCounting.Stack.Minor.Tails
open Residue
set_option maxHeartbeats 1800000

structure Certificate where
  input : Job
  word : ℕ

/-- Little-endian 29-bit entries. Every extracted natural is checked
for equality to the full count, with no reduction on the latter. -/
def Certificate.entry (c : Certificate) (i : ℕ) :=
  (c.word >>> (29*i)) % 536870912

def Certificate.total (c : Certificate) :=
  ((List.range 16).map c.entry).sum

inductive Checked : List Certificate → Prop
  | nil : Checked []
  | cons {c : Certificate} {cs : List Certificate}
      (head : ∀ i : Fin 16, c.input.slice i.val = c.entry i.val)
      (tail : Checked cs) : Checked (c :: cs)

private theorem checked_sum {cs : List Certificate} (h : Checked cs) :
    (cs.map (fun c => ∑ i ∈ Finset.range 16, c.input.slice i)).sum =
      (cs.map Certificate.total).sum := by
  induction h with
  | nil => rfl
  | @cons c cs head _ ih =>
    have one : (∑ i ∈ Finset.range 16, c.input.slice i) = c.total := by
      rw [Certificate.total, sum_range_list]
      exact Finset.sum_congr rfl fun i hi => head ⟨i, Finset.mem_range.mp hi⟩
    rw [List.map_cons, List.sum_cons, one, ih, List.map_cons, List.sum_cons]

/-- Sum over the unpaired visits, retaining every occurrence. -/
def totalJobs (f : Job → ℕ) :=
  ∑ b ∈ Finset.range 256, ((singleCodes b).map fun x => f (job x)).sum

/-- The amount for n consecutive batches starting at b. -/
def Span (b n p : ℕ) : Prop :=
  (∑ i ∈ Finset.range n, ((singleCodes (b+i)).map fun x => (job x).count).sum) = p

theorem Span.join {b n m p q : ℕ} (h : Span b n p) (g : Span (b+n) m q) :
    Span b (n+m) (p+q) := by
  unfold Span at *
  rw [Finset.sum_range_add, h]
  simp only [Nat.add_assoc] at g
  rw [g]

/-- Check the fit of this row together with its ordered list of jobs.
The certificate then needs neither the paired-code prices nor the
aggregate visit and tail reductions. -/
theorem certify {b p : ℕ} (cs : List Certificate) (_hb : b < 256)
    (inputs : (singleCodes b).map job = cs.map Certificate.input ∧
      (singleCodes b).all (fun x => fits x (job x)) = true)
    (amount : (cs.map Certificate.total).sum = p) (h : Checked cs) :
    Span b 1 p := by
  obtain ⟨jobs, ok⟩ := inputs
  let f := fun j : Job => ∑ i ∈ Finset.range 16, j.slice i
  have eq : ((singleCodes b).map (fun x => (job x).count)).sum =
      (((singleCodes b).map job).map f).sum := by
    rw [List.map_map]
    exact congrArg List.sum (List.map_congr_left fun x hx =>
      (slices_eq (List.all_eq_true.mp ok x hx)).symm)
  rw [Span, Finset.sum_range_one, Nat.add_zero, eq, jobs, List.map_map]
  exact (checked_sum h).trans amount

theorem Span.complete {p : ℕ} (h : Span 0 256 p) : totalJobs Job.count = p := by
  simpa only [Span, Nat.zero_add, totalJobs] using h

end HasseCounting.Stack.Minor.Tails
