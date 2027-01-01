import MathProofs.DyadicRank.StoredRetainedJet

/-! A singleton path kernel on the double reads the original middle
bucket plus the copy of the anchor. The identity works for arbitrary
port contents and both coordinates at once. -/
noncomputable section
namespace DyadicRank.StoredRetained
open StoredBody StoredWalk StoredPad
variable {n q p : ℕ} (m : ℕ → PairMod q) (N : Graph n) (b x y : Fin n)

theorem old_middle (z : Fin (n+n) → DualNumber (ZMod q)) (h : x ≠ y) :
    (∑ t : Fin n, Sparse.edge (DualNumber (ZMod q)) (hostList N b) (old x) (old t) * z (old t) *
      Sparse.edge (DualNumber (ZMod q)) (hostList N b) (old t) (old y)) =
        (((group N x).mids y).map fun t => z (old t)).sum := by
  have hd : ((group N x).mids y).Nodup := mids_nodup (hits_nodup N x) y
  rw [← List.sum_toFinset _ hd]
  symm
  refine Eq.trans ?_ (Finset.sum_subset (Finset.subset_univ ((group N x).mids y).toFinset) ?_)
  · refine Finset.sum_congr rfl fun t ht => ?_
    obtain ⟨hl,hr,_⟩ := (middle_spec N x y t).mp (List.mem_toFinset.mp ht)
    simp [Sparse.edge,old_old,hl,hr]
  · intro t _ ht
    have hn : ¬ (t ∈ N x ∧ y ∈ N t ∧ y ≠ x) :=
      fun u => ht (List.mem_toFinset.mpr ((middle_spec N x y t).mpr u))
    by_cases hl : t ∈ N x
    · have hr : y ∉ N t := fun e => hn ⟨hl,e,h.symm⟩
      simp [Sparse.edge,old_old,hr]
    · simp [Sparse.edge,old_old,hl]

theorem extra_middle (z : Fin (n+n) → DualNumber (ZMod q)) :
    (∑ t : Fin n, Sparse.edge (DualNumber (ZMod q)) (hostList N b) (old x) (extra t) * z (extra t) *
      Sparse.edge (DualNumber (ZMod q)) (hostList N b) (extra t) (old y)) = z (extra b) := by
  rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b)]
  · simp [Sparse.edge,old_extra,extra_old]
  · intro t _ ht
    simp [Sparse.edge,old_extra,ht]

theorem kernel_factor (h : x ≠ y) (i : Fin p) :
    Hier.kernel (Sparse.edge (DualNumber (ZMod q)) (hostList N b)) [portRow m (i.val+2)]
      (old x) (old y) =
    readJet m (factor b ((group N x).mids y) i) := by
  simp only [Hier.kernel]
  rw [factor,sum_chain,sum_sides,old_middle N b x y _ h,extra_middle]
  rfl

theorem pair_piece (p : ℕ) (h : x ≠ y) :
    pairValue m p (hostList N b) (old x) (old y) =
      readJet m (piece p b (x,y,(group N x).mids y)) := by
  rw [pairValue,ite_eq_left (old_injective.ne h),piece,prod_chain,mul_comm]
  have he : readJet m (StoredBody.endpoints (x,y,(group N x).mids y)) =
      portRow m 0 (old x) * portRow m 1 (old y) := by
    unfold readJet
    rw [StoredBody.endpoints,eval,dual_mul]
    rfl
  rw [he]
  exact congrArg (· * (portRow m 0 (old x) * portRow m 1 (old y)))
    (congrArg List.prod (List.map_congr_left fun i _ => kernel_factor m N b x y h i))

end DyadicRank.StoredRetained
