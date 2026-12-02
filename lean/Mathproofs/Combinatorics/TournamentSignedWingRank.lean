import Mathproofs.Combinatorics.TournamentFourCoreWindow

/-! Rank-compressed positive signed leaf bundles in an arbitrary-width window. -/

namespace Sumner.FourCore

variable {V : Type*} [DecidableEq V]

/-- A leaf job with the anchor's actual oriented offset in the window.
    Offset is kept separate, so equal credits may occur at distinct anchors. -/
structure RankedJob (V : Type*) where
  offset : ℕ
  job : WindowJob V

def wingExcess (h s : ℕ) : ℤ :=
  if s = 0 then 0 else (h : ℤ) - (s : ℤ) - 1

private theorem offset_count {α : Type*} (offset : α → ℕ) (l : List α)
    (h lo : ℕ) (unique : (l.map offset).Nodup)
    (range : ∀ a ∈ l, lo ≤ offset a ∧ offset a < h) :
    l.length ≤ h - lo := by
  let S := (l.map offset).toFinset
  have hs : S ⊆ Finset.Ico lo h := by
    intro u hu
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
    exact Finset.mem_Ico.mpr (range a ha)
  have hc := Finset.card_le_card hs
  change (l.map offset).toFinset.card ≤ (Finset.Ico lo h).card at hc
  rw [List.toFinset_card_of_nodup unique, List.length_map, Nat.card_Ico] at hc
  exact hc

/-- Descending credit order: a suffix of length r is ascending rank r.
    All earlier jobs and this job have distinct offsets at least this
    credit; they fit into [credit,h). This proves the sorted-rank bound
    without assuming credits are distinct or sorting the offsets. -/
theorem credit_rank (h : ℕ) (pre tail : List (RankedJob V)) (j : RankedJob V)
    (unique : ((pre ++ j :: tail).map RankedJob.offset).Nodup)
    (range : ∀ r ∈ pre ++ j :: tail, r.job.credit ≤ r.offset ∧ r.offset < h)
    (sorted : (pre ++ j :: tail).Pairwise
      (fun r q => q.job.credit ≤ r.job.credit)) :
    j.job.credit + (pre ++ j :: tail).length ≤ h + tail.length := by
  have hn : ((pre ++ [j]).map RankedJob.offset).Nodup := by
    have hfull : (((pre ++ [j]) ++ tail).map RankedJob.offset).Nodup := by
      simpa [List.append_assoc] using unique
    rw [List.map_append] at hfull
    exact hfull.of_append_left
  have hpre := (List.pairwise_append.mp sorted).2.2
  have hinterval : ∀ r ∈ pre ++ [j], j.job.credit ≤ r.offset ∧ r.offset < h := by
    intro r hr
    rcases List.mem_append.mp hr with hp | hj
    · have hrange := range r (List.mem_append.mpr (Or.inl hp))
      have hcredit : j.job.credit ≤ r.job.credit := hpre r hp j (by simp)
      exact ⟨hcredit.trans hrange.1,hrange.2⟩
    · have he : r = j := by simpa using hj
      subst r
      exact range j (by simp)
  have hc := offset_count RankedJob.offset (pre ++ [j]) h j.job.credit hn hinterval
  simp only [List.length_append, List.length_cons, List.length_nil] at hc ⊢
  omega

private theorem length_le_sum_of_positive {α : Type*} (f : α → ℕ) (l : List α)
    (pos : ∀ a ∈ l, 0 < f a) : l.length ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := pos x (by simp)
    have hxs := ih (fun a ha => pos a (by simp [ha]))
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

private theorem ranked_fits_map (h : ℕ) (rows : List (RankedJob V))
    (f : RankedJob V → WindowJob V)
    (unique : (rows.map RankedJob.offset).Nodup)
    (range : ∀ r ∈ rows, r.job.credit ≤ r.offset ∧ r.offset < h)
    (sorted : rows.Pairwise (fun r q => q.job.credit ≤ r.job.credit))
    (credit : ∀ r ∈ rows, (f r).credit = r.job.credit)
    (zeroInside : ∀ r ∈ rows, (f r).inside = 0)
    (positive : ∀ r ∈ rows, 0 < (f r).leaves) :
    Fits (wingExcess h rows.length) (rows.map f) := by
  have hlen : rows.length ≤ h := by
    have hb := offset_count RankedJob.offset rows h 0 unique
      (fun r hr => ⟨Nat.zero_le _, (range r hr).2⟩)
    simpa using hb
  have hb : rows.length ≤ total (rows.map f) := by
    simpa only [total, List.map_map, Function.comp_apply] using
      length_le_sum_of_positive (fun r => (f r).leaves) rows positive
  constructor
  · by_cases hz : rows.length = 0
    · simp only [wingExcess, if_pos hz]
      omega
    · simp only [wingExcess, if_neg hz]
      have hs : 0 < rows.length := by omega
      omega
  · intro pre j tail decomp _
    obtain ⟨P,U,hPU,hP,hU⟩ := List.map_eq_append_iff.mp decomp
    obtain ⟨r,R,hUR,hfr,hR⟩ := List.map_eq_cons_iff.mp hU
    have hall : rows = P ++ r :: R := hPU.trans (congrArg (fun xs => P ++ xs) hUR)
    have hr : r ∈ rows := by rw [hall]; simp
    have hnz : rows.length ≠ 0 := by rw [hall]; simp
    have rank := credit_rank h P R r (hall ▸ unique) (hall ▸ range) (hall ▸ sorted)
    rw [← hall] at rank
    have hcredit := credit r hr
    rw [hfr] at hcredit
    have hmass : R.length ≤ mass tail := by
      rw [← hR]
      have ppos (q : RankedJob V) (hq : q ∈ R) : 0 < (f q).demand := by
        have hq' : q ∈ rows := by rw [hall]; simp [hq]
        simpa [WindowJob.demand, zeroInside q hq'] using positive q hq'
      simpa only [mass, List.map_map, Function.comp_apply] using
        length_le_sum_of_positive (fun q => (f q).demand) R ppos
    simp only [wingExcess, if_neg hnz]
    omega

/-- Check the actual profile and its cap in one shot, with no in-window leaves. -/
theorem ranked_fits_and_cap (h : ℕ) (rows : List (RankedJob V))
    (unique : (rows.map RankedJob.offset).Nodup)
    (range : ∀ r ∈ rows, r.job.credit ≤ r.offset ∧ r.offset < h)
    (sorted : rows.Pairwise (fun r q => q.job.credit ≤ r.job.credit))
    (zeroInside : ∀ r ∈ rows, r.job.inside = 0)
    (positive : ∀ r ∈ rows, 0 < r.job.leaves) :
    Fits (wingExcess h rows.length) (rows.map RankedJob.job) ∧
    Fits (wingExcess h rows.length) ((rows.map RankedJob.job).map WindowJob.cap) := by
  constructor
  · exact ranked_fits_map h rows RankedJob.job unique range sorted
      (fun _ _ => rfl) zeroInside positive
  · rw [List.map_map]
    apply ranked_fits_map h rows (fun r => r.job.cap) unique range sorted
    · intro r _
      rfl
    · intro r hr
      exact zeroInside r hr
    · intro r hr
      change 0 < min r.job.leaves 3
      exact lt_min (positive r hr) (by decide)

/-- Sort by descending credit even when credits tie, without sorting or
    otherwise changing any job's actual anchor, capacity, or multiplicity. -/
theorem exists_sorted_rank_jobs (rows : List (RankedJob V)) :
    ∃ sorted : List (RankedJob V), sorted.Perm rows ∧
      sorted.Pairwise (fun r q => q.job.credit ≤ r.job.credit) := by
  let le := fun r q : RankedJob V => decide (q.job.credit ≤ r.job.credit)
  have htrans : ∀ a b c : RankedJob V, le a b = true → le b c = true → le a c = true := by
    intro a b c hab hbc
    have hab' : b.job.credit ≤ a.job.credit := by simpa [le] using hab
    have hbc' : c.job.credit ≤ b.job.credit := by simpa [le] using hbc
    simpa [le] using hbc'.trans hab'
  have htotal : ∀ a b : RankedJob V, (le a b || le b a) = true := by
    intro a b
    rcases le_total b.job.credit a.job.credit with hab | hba
    · simp [le, hab]
    · simp [le, hba]
  refine ⟨rows.mergeSort le, List.mergeSort_perm rows le,?_⟩
  simpa [le] using List.pairwise_mergeSort htrans htotal rows

/-- Concrete disjoint placement of all jobs of a sign, under actual
    compatible-pool estimates. No capped-state table is assumed: the
    rank argument constructs the entire prerequisite Fits certificate. -/
theorem rank_wing_allocation (h : ℕ) (W : ℤ) (rows : List (RankedJob V))
    (unique : (rows.map RankedJob.offset).Nodup)
    (range : ∀ r ∈ rows, r.job.credit ≤ r.offset ∧ r.offset < h)
    (zeroInside : ∀ r ∈ rows, r.job.inside = 0)
    (positive : ∀ r ∈ rows, 0 < r.job.leaves)
    (width : W = 2 * (total (rows.map RankedJob.job) : ℤ) + wingExcess h rows.length)
    (feedback : ∀ r ∈ rows, W - (r.job.credit : ℤ) ≤ 2 * (r.job.pool.card : ℤ)) :
    ∃ sorted : List (RankedJob V), sorted.Perm rows ∧
      ∃ U : Finset V, Allocation (sorted.map RankedJob.job) U := by
  obtain ⟨sorted,hperm,hsorted⟩ := exists_sorted_rank_jobs rows
  have hsub : ∀ r ∈ sorted, r ∈ rows := fun _ hr => hperm.mem_iff.mp hr
  have hcert := (ranked_fits_and_cap h sorted ((hperm.map RankedJob.offset).nodup_iff.mpr unique)
    (fun r hr => range r (hsub r hr)) hsorted
    (fun r hr => zeroInside r (hsub r hr)) (fun r hr => positive r (hsub r hr))).2
  have hsum : total (sorted.map RankedJob.job) = total (rows.map RankedJob.job) := by
    simpa only [total, List.map_map, Function.comp_apply] using
      (hperm.map (fun r => r.job.leaves)).sum_nat
  have hW : W = 2 * (total (sorted.map RankedJob.job) : ℤ) + wingExcess h sorted.length := by
    rw [hsum, hperm.length_eq]
    exact width
  have hvalid : ∀ j ∈ sorted.map RankedJob.job, j.valid := by
    intro j hj
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hj
    simp [WindowJob.valid, zeroInside r (hsub r hr)]
  have hfeedback : ∀ j ∈ sorted.map RankedJob.job,
      W - (j.credit : ℤ) ≤ 2 * (j.pool.card : ℤ) := by
    intro j hj
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hj
    exact feedback r (hsub r hr)
  exact ⟨sorted,hperm,alloc_of_capped_window _ W _ hvalid hcert hW hfeedback⟩

/-- The mixed-sign host-order inequality. h is the window width, k the core
    order, and l the total number of leaves. -/
theorem two_wing_sumner_criterion (h k l sl sr : ℕ)
    (hl : 0 < sl) (hr : 0 < sr) :
    ((h : ℤ) + 2 * (l : ℤ) + wingExcess h sl + wingExcess h sr
      ≤ 2 * ((k : ℤ) + (l : ℤ)) - 2) ↔
      (3 * h ≤ 2 * k + sl + sr) := by
  have hll : sl ≠ 0 := by omega
  have hrr : sr ≠ 0 := by omega
  simp only [wingExcess, if_neg hll, if_neg hrr]
  omega

/-- The one-sign host-order inequality, including the empty wing cost 0. -/
theorem one_wing_sumner_criterion (h k l s : ℕ) (hs : 0 < s) :
    ((h : ℤ) + 2 * (l : ℤ) + wingExcess h s + wingExcess h 0
      ≤ 2 * ((k : ℤ) + (l : ℤ)) - 2) ↔
      (2 * h + 1 ≤ 2 * k + s) := by
  have hss : s ≠ 0 := by omega
  simp only [wingExcess, if_neg hss, if_pos rfl]
  omega

#print axioms Sumner.FourCore.credit_rank
#print axioms Sumner.FourCore.ranked_fits_and_cap
#print axioms Sumner.FourCore.exists_sorted_rank_jobs
#print axioms Sumner.FourCore.rank_wing_allocation

#print axioms Sumner.FourCore.two_wing_sumner_criterion
#print axioms Sumner.FourCore.one_wing_sumner_criterion

end Sumner.FourCore
