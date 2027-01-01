import MathProofs.DyadicRank.StoredRetainedRows

/-! Restrict the dense contraction to the active pairs. A missing
bucket contributes zero through the first active middle copy. The
other vacant rows are allowed to use that same anchor with unit mass. -/
noncomputable section
namespace DyadicRank.StoredRetained
open StoredBody StoredWalk StoredPad
variable {n q p : ℕ} (m : ℕ → PairMod q) (N : Graph n) (b : Fin n)

theorem inactive_pair (hp : 0 < p) (hz : portRow m 2 (extra b) = 0)
    (x y : Fin n) (hy : y ∉ (group N x).keys) :
    pairValue m p (hostList N b) (old x) (old y) = 0 := by
  by_cases h : x = y
  · simp [pairValue,h]
  have he : (group N x).mids y = [] :=
    Classical.byContradiction fun hn => hy ((mem_keys (hits N x) y).mpr hn)
  rw [pair_piece m N b x y p h,he,piece,prod_chain]
  refine mul_eq_zero_of_left (List.prod_eq_zero ?_) _
  exact List.mem_map.mpr ⟨⟨0,hp⟩,List.mem_finRange _,hz⟩

theorem row_jobs (hp : 0 < p) (hz : portRow m 2 (extra b) = 0) (x : Fin n) :
    ((jobs N x).map fun t => readJet m (piece p b t)).sum =
      ∑ y : Fin n, pairValue m p (hostList N b) (old x) (old y) := by
  have hd : (group N x).keys.Nodup := keys_nodup (hits N x)
  simp only [jobs,List.map_map,Function.comp_def]
  rw [← List.sum_toFinset _ hd]
  calc
    _ = ∑ y ∈ (group N x).keys.toFinset, pairValue m p (hostList N b) (old x) (old y) := by
      refine Finset.sum_congr rfl fun y hy => ?_
      obtain ⟨_,_,_,h⟩ := (key_spec N x y).mp (List.mem_toFinset.mp hy)
      exact (pair_piece m N b x y p h.symm).symm
    _ = _ := Finset.sum_subset (Finset.subset_univ _)
      (fun y _ hy => inactive_pair m N b hp hz x y (fun h => hy (List.mem_toFinset.mpr h)))

theorem flat_jobs (f : Pair n → DualNumber (ZMod q)) (xs : List (Fin n)) :
    ((xs.flatMap (jobs N)).map f).sum = (xs.map fun x => ((jobs N x).map f).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]

theorem dense_formula (hp : 0 < p) (hz : portRow m 2 (extra b) = 0)
    (hu : ∀ x : Fin n, portRow m 0 (extra x) = 0)
    (hv : ∀ y : Fin n, portRow m 1 (extra y) = 0) :
    (∑ x, ∑ y, pairValue m p (hostList N b) x y) = readJet m (formula p N b) := by
  have hl (x : Fin n) (y : Fin (n+n)) :
      pairValue m p (hostList N b) (extra x) y = 0 := by
    simp [pairValue,hu]
  have hr (x y : Fin n) :
      pairValue m p (hostList N b) (old x) (extra y) = 0 := by
    simp [pairValue,hv]
  have hs : readJet m (.port (loc n 0 (n+b.val))) = 0 := hu b
  have hi : (List.finRange n).toFinset = Finset.univ := by ext x; simp
  rw [formula,sum_chain,hs,add_zero,work,flat_jobs,
    ← List.sum_toFinset _ (List.nodup_finRange n),hi,sum_sides]
  simp only [hl,Finset.sum_const_zero,add_zero]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sum_sides,row_jobs m N b hp hz x]
  simp only [hr,Finset.sum_const_zero,add_zero]

end DyadicRank.StoredRetained
