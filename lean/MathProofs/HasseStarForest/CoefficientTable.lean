import MathProofs.HasseStarForest.IntervalGrouping

/-! Truncated coefficient tables for the supplied interval-star blocks. -/

namespace HasseStarForest.IntervalGrouping
open Finset

variable {E : Type} {N : ℕ}

/-- Read only the previous row, including when the shift is zero. -/
def advance (w : ℕ) (v : Vector ℤ N) : Vector ℤ N :=
  Vector.ofFn fun h => v[h.val] - if w ≤ h.val then v[h.val - w]'(by omega) else 0

/-- Charge one write per output cell, including the initial row. -/
def build (N : ℕ) : List ℕ → Vector ℤ N × ℕ
  | [] => (Vector.ofFn fun h => if h.val = 0 then 1 else 0, N)
  | w :: ws =>
    let prev := build N ws
    (advance w prev.1, prev.2 + N)

abbrev table (N : ℕ) (ws : List ℕ) := (build N ws).1

theorem writes (N : ℕ) (ws : List ℕ) : (build N ws).2 = (ws.length + 1) * N := by
  induction ws with
  | nil => simp [build]
  | cons w ws ih => simp only [build, ih, List.length_cons, Nat.succ_mul]

theorem signedCoeff_insert [DecidableEq E] (s : Finset E) (d : E → ℕ)
    (e : E) (he : e ∉ s) (h : ℕ) :
    signedCoeff (insert e s) d h = signedCoeff s d h -
      if d e ≤ h then signedCoeff s d (h - d e) else 0 := by
  have miss : ∀ u ∈ s.powerset, e ∉ u :=
    fun _ hu hem => he (mem_powerset.mp hu hem)
  have dis : Disjoint s.powerset (s.powerset.image (insert e)) := by
    refine disjoint_left.mpr fun u hu hv => ?_
    obtain ⟨v, _, rfl⟩ := mem_image.mp hv
    exact miss _ hu (mem_insert_self _ _)
  have inj : Set.InjOn (insert e) (↑s.powerset : Set (Finset E)) := by
    intro u hu v hv eq
    simpa [miss u hu, miss v hv] using congrArg (fun t : Finset E => t.erase e) eq
  simp only [signedCoeff, sum_filter, powerset_insert, sum_union dis, sum_image inj]
  rw [sub_eq_add_neg]
  congr 1
  split
  · rw [← sum_neg_distrib]
    refine sum_congr rfl fun u hu => ?_
    rw [sum_insert (miss u hu), card_insert_of_notMem (miss u hu), pow_succ]
    simp only [mul_neg, mul_one]
    split_ifs <;> first | omega | simp
  · rw [neg_zero]
    refine sum_eq_zero fun u hu => ?_
    rw [sum_insert (miss u hu), ite_eq_right (by omega)]


theorem table_spec [DecidableEq E] (d : E → ℕ) (l : List E) (hl : l.Nodup)
    (h : Fin N) :
    ((table N (l.map d))[h.val] : ℚ) = signedCoeff l.toFinset d h.val := by
  induction l generalizing h with
  | nil =>
    simp [table, build, signedCoeff, sum_filter, eq_comm]
  | cons e l ih =>
    obtain ⟨he, hn⟩ := List.nodup_cons.mp hl
    rw [List.toFinset_cons, signedCoeff_insert _ _ _ (by simpa using he)]
    simp only [List.map_cons, table, build, advance, Vector.getElem_ofFn, Int.cast_sub]
    split
    · rw [ih hn h, ih hn ⟨h.val - d e, by omega⟩]
    · simp [ih hn h]

/-- Every intermediate row has entries of magnitude at most two to the
number of items processed, even for repeated or zero sizes. -/
theorem table_bound (ws : List ℕ) (h : Fin N) :
    |(table N ws)[h.val]| ≤ (2 : ℤ) ^ ws.length := by
  induction ws generalizing h with
  | nil => simp [table, build]; split <;> norm_num
  | cons w ws ih =>
    simp only [table, build, advance, Vector.getElem_ofFn, List.length_cons, pow_succ]
    have h₁ := abs_le.mp (ih h)
    have h₂ := abs_le.mp (ih ⟨h.val - w, by omega⟩)
    dsimp only [table] at h₁ h₂
    rw [abs_le]
    split <;> constructor <;> omega

open ItemPolynomial OrderedIntegral

/-- Replace every subset sum in the grouped moment by a bounded row lookup.
The enumeration of a slot is immaterial by table_spec. -/
theorem tableMoment {K : ℕ} [Fintype E] (src : E → Fin K) (dst : E → Option (Fin K))
    (d : E → ℕ) (D : Fin K → ℕ) :
    orderedMoment (oraclePoly ℚ src dst d D) =
      ∑ h ∈ Fintype.piFinset (fun i => range (mass src dst d i + 1)),
        (∏ i, ((table (mass src dst d i + 1)
          ((items src dst i).toList.map d))[h i]?.getD 0 : ℚ)) *
          monoDen (fun t => D t + ∑ i, contribution i (h i) (mass src dst d i - h i) t) := by
  classical
  rw [groupedMoment]
  refine sum_congr rfl fun h hh => ?_
  congr 1
  refine prod_congr rfl fun i _ => ?_
  have hi : h i < mass src dst d i + 1 :=
    mem_range.mp (Fintype.mem_piFinset.mp hh i)
  have ht := table_spec d _ (items src dst i).nodup_toList ⟨h i, hi⟩
  simpa [hi] using ht.symm
end HasseStarForest.IntervalGrouping
