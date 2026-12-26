import MathProofs.HasseStarForest.IntervalStarHasse

/-! # Cut loads and conservation

Items `e` carry a source anchor `src e`, an optional destination anchor `dst e` (`none` is the
virtual sink) and a positive size `d e`.  The load crossing the cut behind anchor `t - 1` is the
total size of the selected items that start before the cut and end at or after it.
`exact_load_iff` identifies "load `T` on every one of the `K` cuts" with "source supply `T` and
conservation at every internal node", by successive differences.  This is the first paragraph of
§2 of the written reduction. -/

namespace HasseStarForest.Cut

open scoped BigOperators

variable {K : ℕ} {E : Type*}

/-- The destination as a node index in `Fin (K+1)`; `none` is the sink `K`. -/
def dstNode (dst : E → Option (Fin K)) (e : E) : Fin (K + 1) :=
  match dst e with
  | none => Fin.last K
  | some j => Fin.castSucc j

@[simp] theorem dstNode_eq_last {dst : E → Option (Fin K)} {e : E} :
    dstNode dst e = Fin.last K ↔ dst e = none := by
  cases hdst : dst e <;> simp [dstNode, hdst]

@[simp] theorem dstNode_eq_castSucc {dst : E → Option (Fin K)} {e : E} {j : Fin K} :
    dstNode dst e = Fin.castSucc j ↔ dst e = some j := by
  cases hdst : dst e with
  | none =>
    simp only [dstNode, hdst]
    constructor
    · intro h; exact absurd h.symm (Fin.castSucc_ne_last j)
    · intro h; cases h
  | some j' => simp [dstNode, hdst]

/-- Every item points forward, towards the sink. -/
def Forward (src : E → Fin K) (dst : E → Option (Fin K)) : Prop :=
  ∀ e, (src e).val < (dstNode dst e).val

theorem Forward.of_lt {src : E → Fin K} {dst : E → Option (Fin K)}
    (h : ∀ e j, dst e = some j → src e < j) : Forward src dst := by
  intro e
  cases hdst : dst e with
  | none =>
    have := (src e).isLt
    simp only [dstNode, hdst]
    simp
  | some j =>
    have hlt := h e j hdst
    simp only [dstNode, hdst, Fin.val_castSucc]
    exact Fin.lt_def.mp hlt

/-- Total size of the items in `S` leaving node `t`. -/
def outflow (src : E → Fin K) (d : E → ℕ) (S : Finset E) (t : ℕ) : ℤ :=
  ∑ e ∈ S, if (src e).val = t then (d e : ℤ) else 0

/-- Total size of the items in `S` entering node `t`. -/
def inflow (dst : E → Option (Fin K)) (d : E → ℕ) (S : Finset E) (t : ℕ) : ℤ :=
  ∑ e ∈ S, if (dstNode dst e).val = t then (d e : ℤ) else 0

/-- Load crossing the cut between nodes `t - 1` and `t`. -/
def cutLoad (src : E → Fin K) (dst : E → Option (Fin K)) (d : E → ℕ) (S : Finset E) (t : ℕ) : ℤ :=
  ∑ e ∈ S, if (src e).val < t ∧ t ≤ (dstNode dst e).val then (d e : ℤ) else 0

theorem cutLoad_nonneg (src : E → Fin K) (dst : E → Option (Fin K)) (d : E → ℕ) (S : Finset E)
    (t : ℕ) : 0 ≤ cutLoad src dst d S t :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> simp

theorem cutLoad_le (src : E → Fin K) (dst : E → Option (Fin K)) (d : E → ℕ) (S : Finset E) (t : ℕ) :
    cutLoad src dst d S t ≤ ∑ e ∈ S, (d e : ℤ) := by
  apply Finset.sum_le_sum
  intro e _
  split_ifs <;> simp

@[simp] theorem inflow_zero (h : Forward src dst) (d : E → ℕ) (S : Finset E) :
    inflow dst d S 0 = 0 := by
  unfold inflow
  apply Finset.sum_eq_zero
  intro e _
  have hlt := h e
  split_ifs <;> omega

theorem cutLoad_zero (src : E → Fin K) (dst : E → Option (Fin K)) (d : E → ℕ) (S : Finset E) :
    cutLoad src dst d S 0 = 0 := by
  unfold cutLoad
  apply Finset.sum_eq_zero
  intro e _
  have := (src e).isLt
  split_ifs <;> omega

/-- Moving the cut one node forward adds what leaves node `t` and removes what enters it. -/
theorem cutLoad_succ (h : Forward src dst) (d : E → ℕ) (S : Finset E) (t : ℕ) :
    cutLoad src dst d S (t + 1) =
      cutLoad src dst d S t + (outflow src d S t - inflow dst d S t) := by
  have key : ∀ e ∈ S,
      (if (src e).val < t + 1 ∧ t + 1 ≤ (dstNode dst e).val then (d e : ℤ) else 0) =
        (if (src e).val < t ∧ t ≤ (dstNode dst e).val then (d e : ℤ) else 0) +
          ((if (src e).val = t then (d e : ℤ) else 0) -
            (if (dstNode dst e).val = t then (d e : ℤ) else 0)) := by
    intro e _
    have hlt := h e
    split_ifs <;> omega
  unfold cutLoad outflow inflow
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, ← Finset.sum_sub_distrib]

/-- The load at cut `t` is the accumulated net outflow of nodes `0, …, t-1`. -/
theorem cutLoad_eq_sum (h : Forward src dst) (d : E → ℕ) (S : Finset E) (t : ℕ) :
    cutLoad src dst d S t =
      ∑ s ∈ Finset.range t, (outflow src d S s - inflow dst d S s) := by
  induction t with
  | zero => simp [cutLoad_zero]
  | succ t ih => rw [Finset.sum_range_succ, ← ih, ← cutLoad_succ h]

/-- Constant load `T` across all `K` cuts is the source supply `T` together with conservation at
every internal node `1, …, K-1`. -/
theorem exact_load_iff (h : Forward src dst) (d : E → ℕ) (S : Finset E) (T : ℤ) (hK : 0 < K) :
    (∀ t ∈ Finset.range K, cutLoad src dst d S (t + 1) = T) ↔
      (outflow src d S 0 = T ∧ ∀ t, 1 ≤ t → t < K → outflow src d S t = inflow dst d S t) := by
  constructor
  · intro ht
    have h0 : cutLoad src dst d S 1 = T := ht 0 (Finset.mem_range.2 hK)
    rw [cutLoad_eq_sum h, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h0
    refine ⟨by rw [← h0, inflow_zero h]; ring, ?_⟩
    intro t h1 hKt
    have ha : cutLoad src dst d S (t + 1) = T := ht t (Finset.mem_range.2 hKt)
    have hb : cutLoad src dst d S t = T := by
      have := ht (t - 1) (by rw [Finset.mem_range]; omega)
      rwa [Nat.sub_add_cancel h1] at this
    rw [cutLoad_eq_sum h, Finset.sum_range_succ] at ha
    rw [cutLoad_eq_sum h] at hb
    rw [← hb] at ha
    have hz : outflow src d S t - inflow dst d S t = 0 := by linarith
    linarith
  · rintro ⟨h0, hc⟩ t ht
    have hall : ∀ u, 1 ≤ u → u ≤ K → cutLoad src dst d S u = T := by
      intro u
      induction u with
      | zero => omega
      | succ u ih =>
        intro hu h1
        by_cases huz : u = 0
        · subst u
          rw [cutLoad_eq_sum h, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ← h0,
            inflow_zero h, sub_zero]
        · rw [cutLoad_succ h, hc u (by omega) (by omega), ih (by omega) (by omega), sub_self,
            add_zero]
    exact hall (t + 1) (by omega) (by simpa using ht)

end HasseStarForest.Cut
