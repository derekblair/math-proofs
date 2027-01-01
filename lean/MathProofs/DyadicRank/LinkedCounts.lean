import MathProofs.DyadicRank.LinkedRates

/-! Count all pushed cells before the endpoint and arity tests.
The partition into copied and skipped cells includes the diagonal. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Linked
open Packed Finset
open Route (Input Panel)
variable {n p : ℕ}

theorem accepted_sum (x : Fin n) (ts : List (Key n)) :
    accepted x ts = ∑ y, (images (group x ts) y).length := by
  induction ts with
  | nil => simp [accepted,group,images]
  | cons t ts ih =>
    obtain ⟨a,y⟩ := t
    by_cases h : a ≠ x ∧ a ≠ y
    · have he (z : Fin n) :
          (images (record a y (group x ts)) z).length =
          (images (group x ts) z).length + if z = y then 1 else 0 := by
        by_cases hz : z = y <;> simp [read_record,hz]
      rw [accepted,group,ite_eq_left h,ite_eq_left h,ih]
      simp_rw [he]
      rw [sum_add_distrib]
      simp
    · rw [accepted,group,ite_eq_right h,ite_eq_right h,ih]

theorem nodeCount_eq (N : Input n) :
    nodeCount (prepare N).1 = ∑ t : Key n, (allowed N t.1 t.2).card := by
  rw [nodeCount,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [accepted_sum]
  refine sum_congr rfl fun y _ => ?_
  obtain ⟨hd,he⟩ := bucket_spec N x y
  rw [← List.toFinset_card_of_nodup hd,he]

def skipped (N : Input n) (p : ℕ) :=
  ∑ t : Key n, if t.1 ≠ t.2 ∧ p ≤ (allowed N t.1 t.2).card then 0
    else (allowed N t.1 t.2).card

theorem partition (N : Input n) (hp : 0 < p) :
    imageCount N p + skipped N p = nodeCount (prepare N).1 := by
  rw [imageCount,ite_eq_right hp.ne',eligible,sum_filter,skipped,← sum_add_distrib,nodeCount_eq]
  refine sum_congr rfl fun t _ => ?_
  by_cases h : t.1 ≠ t.2 ∧ p ≤ (allowed N t.1 t.2).card <;> simp [h]

theorem touched_nodes (b : Panel n) : touchedCount b ≤ nodeCount b := by
  refine sum_le_sum fun x _ => ?_
  generalize events b x = ts
  induction ts with
  | nil => exact le_rfl
  | cons t ts ih =>
    obtain ⟨a,y⟩ := t
    by_cases he : a ≠ x ∧ a ≠ y
    · simp only [group,accepted,ite_eq_left he,record]
      split
      · exact Nat.succ_le_succ ih
      · exact ih.trans (Nat.le_succ _)
    · simpa only [group,accepted,ite_eq_right he] using ih

private theorem accept_all (x : Fin n) (ts : List (Key n))
    (h : ∀ t ∈ ts, t.1 ≠ x ∧ t.1 ≠ t.2) : accepted x ts = ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨a,y⟩ := t
    have he : a ≠ x ∧ a ≠ y := h (a,y) (by simp)
    rw [accepted,ite_eq_left he,List.length_cons,ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]

theorem loopless_row (N : Input n) (hn : ∀ x, x ∉ N x) (x : Fin n) :
    accepted x (events (prepare N).1 x) = (events (prepare N).1 x).length := by
  apply accept_all
  rintro ⟨a,y⟩ ht
  obtain ⟨ha,hy⟩ := ((events_spec N x).2 a y).mp ht
  exact ⟨fun e => hn x ((show a = x from e) ▸ ha),fun e => hn a ((show a = y from e).symm ▸ hy)⟩

theorem loopless_nodes (N : Input n) (hn : ∀ x, x ∉ N x) :
    nodeCount (prepare N).1 = walks N := by
  rw [nodeCount,← events_total]
  exact sum_congr rfl fun x _ => loopless_row N hn x

end DyadicRank.Sieve.Pinned.Discovery.Linked
