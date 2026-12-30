import HasseEdgeMasks

/-! Restore the appended row to its machine position. The same
permutation works at every point, so it multiplies every difference
by the sign multiplying the head. This argument is for retention and
sign stability only. A signed bit count need not survive reordering. -/
namespace HasseCounting.Stack.Minor
open Grid Differences
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

private theorem difference_neg (f : ℕ → ℤ) (j a : ℕ) :
    difference j (fun t => -f t) a = -difference j f a := by
  induction j generalizing a with
  | zero => rfl
  | succ j ih =>
    rw [change_one, ih, ih, change_one]
    ring

private theorem permute_curve {n : ℕ} {A B : ℕ → ℕ → ℕ → ℤ}
    (ok : GridCurve n A) (σ : Equiv.Perm (Fin n))
    (eq : ∀ t (i j : Fin n), B t i j = A t (σ i) j) : GridCurve n B := by
  have perm (t : ℕ) : detCurve n B t = (Equiv.Perm.sign σ : ℤ) * detCurve n A t := by
    let M := Matrix.of fun i j : Fin n => A t i j
    have h : (Matrix.of fun i j : Fin n => B t i j) = M.submatrix σ id := by
      ext i j
      exact eq t i j
    rw [detCurve, h, Matrix.det_permute]
    rfl
  have same : detCurve n B = detCurve n A ∨ detCurve n B = fun t => -detCurve n A t := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h
    · left
      funext t
      simp [perm t, h]
    · right
      funext t
      simp [perm t, h]
  rcases same with h|h
  · simpa only [GridCurve, SignRow, h] using ok
  · simpa only [GridCurve, SignRow, h, difference_neg, neg_mul_neg, ne_eq, neg_eq_zero] using ok

private theorem sorted_rows {n : ℕ} (xs : List ℕ) (size : xs.length = n)
    (nd : xs.Nodup) (bound : ∀ x ∈ xs, x < 6) :
    ∃ rs ∈ (List.range 6).sublistsLen n, ∃ σ : Equiv.Perm (Fin n),
      ∀ i : Fin n, rs.getD (σ i) 0 = xs.getD i 0 := by
  let rs := (List.range 6).filter fun i => decide (i ∈ xs)
  have sorted : rs.Nodup := List.Nodup.filter _ List.nodup_range
  have perm : List.Perm xs rs := by
    refine (List.perm_ext_iff_of_nodup nd sorted).mpr ?_
    intro x
    simp only [rs, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun h => ⟨bound x h,h⟩, fun h => h.2⟩
  have len := perm.length_eq.symm.trans size
  refine ⟨rs, List.mem_sublistsLen.mpr ⟨List.filter_sublist, len⟩, ?_⟩
  have fit (i : Fin n) : i.val < xs.length := by rw [size]; exact i.isLt
  have move (i : Fin n) : ∃ j : Fin n, rs.getD j 0 = xs.getD i 0 := by
    have hi := fit i
    have hit : xs[i.val] ∈ rs := perm.mem_iff.mp (List.getElem_mem _)
    obtain ⟨j,hj,e⟩ := List.getElem_of_mem hit
    refine ⟨⟨j, hj.trans_eq len⟩, ?_⟩
    change rs.getD j 0 = xs.getD i 0
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hi]
    exact e
  choose f hf using move
  have inj : Function.Injective f := by
    intro i j h
    have e : xs.getD i 0 = xs.getD j 0 := by rw [← hf, ← hf, h]
    rw [List.getD_eq_getElem _ _ (fit i), List.getD_eq_getElem _ _ (fit j)] at e
    exact Fin.ext (nd.getElem_inj_iff.mp e)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), hf⟩

theorem edge_large_round (w : List ℕ) (len : w.length = 16) (bits : ∀ d ∈ w, d < 2)
    (lo : 2 < (picks w 0 10).length) (same : (picks w 0 10).length = (picks w 10 6).length) :
    GridCurve (picks w 0 10).length
      (fun t => sub (pt (acceptZ 2) powerZ t) (picks w 10 6) (picks w 0 10)) ∧
    ∀ k ∈ skips w 10 6, GridCurve ((picks w 0 10).length+1)
      (fun t => augSub (pt (acceptZ 2) powerZ t) (picks w 10 6) (picks w 0 10) k) := by
  have hi : (picks w 0 10).length ≤ 6 := by
    rw [same]
    exact length_picks_le w 10 6
  have ok := edge_large_rows w len bits lo hi
  simp only [checkLargeRows, Bool.and_eq_true, List.all_eq_true] at ok
  constructor
  · refine checkLargeCurve_sound lo hi _ (ok.1 _ (List.mem_sublistsLen.mpr
      ⟨List.filter_sublist, same.symm⟩)) ?_
    intro i j a
    simp only [sub, pt, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
    ring
  · intro k hk
    have nd : (picks w 10 6 ++ [k]).Nodup := by
      refine List.nodup_append.mpr ⟨nodup_picks _ _ _, by simp, ?_⟩
      intro i hi' j hj e
      have ik : i = k := e.trans (List.mem_singleton.mp hj)
      rw [ik] at hi'
      exact (mem_picks.mp hi').2 (mem_skips.mp hk).2
    have bound : ∀ x ∈ picks w 10 6 ++ [k], x < 6 := by
      intro x hx
      rcases List.mem_append.mp hx with h|h
      · exact lt_of_mem_picks h
      rw [List.mem_singleton.mp h]
      exact lt_of_mem_skips hk
    obtain ⟨rs,mem,σ,move⟩ := sorted_rows (n := (picks w 0 10).length+1)
      (picks w 10 6 ++ [k]) (by rw [List.length_append, List.length_singleton, same]) nd bound
    have size := (List.mem_sublistsLen.mp mem).1.length_le
    rw [(List.mem_sublistsLen.mp mem).2, List.length_range] at size
    have good : GridCurve ((picks w 0 10).length+1) (extraTable (picks w 0 10) rs) := by
      refine checkLargeCurve_sound (by omega) size _ (ok.2 rs mem) ?_
      intro i j a
      by_cases hj : j = (picks w 0 10).length
      · simp [extraTable, hj]
      simp only [extraTable, ite_eq_right hj, sub, pt, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
      ring
    refine permute_curve good σ ?_
    intro t i j
    simp only [augSub, extraTable, sub, move]

end HasseCounting.Stack.Minor
