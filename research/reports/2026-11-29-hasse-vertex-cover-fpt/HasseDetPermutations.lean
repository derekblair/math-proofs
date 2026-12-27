import HasseDetFees

/-! Swap two positions before summing over permutations. Both
orientations have the same aggregate charge, even for an asymmetric
fee. Together they traverse every off-diagonal digit pair once. -/
namespace HasseCounting.Stack.Det

private theorem swap_sum {m : ℕ} (i j : Fin m) (f : ℕ → ℕ → ℕ) :
    (∑ σ : Equiv.Perm (Fin m), f (σ i).val (σ j).val) =
      ∑ σ : Equiv.Perm (Fin m), f (σ j).val (σ i).val := by
  let R := fun σ : Equiv.Perm (Fin m) => (Equiv.swap i j).trans σ
  have twice (σ : Equiv.Perm (Fin m)) : R (R σ) = σ := by
    ext k
    simp [R]
  let e : Equiv.Perm (Equiv.Perm (Fin m)) := ⟨R, R, twice, twice⟩
  apply Fintype.sum_equiv e
  intro σ
  change f (σ i).val (σ j).val = f (R σ j).val (R σ i).val
  simp [R]

private def oriented {m : ℕ} (f : ℕ → ℕ → ℕ) (σ : Equiv.Perm (Fin m)) :=
  ∑ i : Fin m, ∑ j ∈ Finset.Iio i, f (σ i).val (σ j).val

private theorem swap_total (m : ℕ) (f : ℕ → ℕ → ℕ) :
    (∑ σ : Equiv.Perm (Fin m), oriented f σ) =
      ∑ σ : Equiv.Perm (Fin m), oriented (fun x y => f y x) σ := by
  unfold oriented
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => swap_sum i j f

private theorem triangle {m : ℕ} (f : ℕ → ℕ → ℕ) (σ : Equiv.Perm (Fin m)) :
    oriented f σ = ∑ i : Fin m, ∑ j : Fin m, if j < i then f (σ i).val (σ j).val else 0 := by
  unfold oriented
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter]
  have h : (Finset.univ.filter fun j => j < i) = Finset.Iio i := by
    ext j
    simp
  rw [h]

private theorem both {m : ℕ} (f : ℕ → ℕ → ℕ) (σ : Equiv.Perm (Fin m)) :
    oriented f σ + oriented (fun x y => f y x) σ =
      ∑ x ∈ Finset.range m, ∑ y ∈ Finset.range m, offFee f x y := by
  have square : (∑ i : Fin m, ∑ j : Fin m, offFee f (σ i).val (σ j).val) =
      ∑ x ∈ Finset.range m, ∑ y ∈ Finset.range m, offFee f x y := by
    have row (x : ℕ) : (∑ j : Fin m, offFee f x (σ j).val) =
        ∑ y ∈ Finset.range m, offFee f x y := by
      rw [Equiv.sum_comp σ (fun j => offFee f x j.val), Fin.sum_univ_eq_sum_range (offFee f x)]
    simp only [row]
    rw [Equiv.sum_comp σ (fun i => ∑ y ∈ Finset.range m, offFee f i.val y),
      Fin.sum_univ_eq_sum_range (fun x => ∑ y ∈ Finset.range m, offFee f x y)]
  rw [← square, triangle, triangle]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hit : (σ i).val = (σ j).val ↔ i = j :=
    ⟨fun h => σ.injective (Fin.ext h), fun h => by rw [h]⟩
  rcases lt_trichotomy i j with h | h | h
  · simp [offFee, hit, h, h.ne, not_lt_of_ge h.le]
  · subst j
    simp [offFee]
  · simp [offFee, hit, h, h.ne', not_lt_of_ge h.le]

theorem permutation_pairs (m : ℕ) (f : ℕ → ℕ → ℕ) :
    (∑ σ : Equiv.Perm (Fin m), doubles m f (List.ofFn fun i => (σ i : ℕ))) =
      (m.factorial * (∑ x ∈ Finset.range m, ∑ y ∈ Finset.range m, offFee f x y)) / 2 := by
  have h : (∑ σ : Equiv.Perm (Fin m), oriented f σ) +
      (∑ σ : Equiv.Perm (Fin m), oriented (fun x y => f y x) σ) =
      m.factorial * (∑ x ∈ Finset.range m, ∑ y ∈ Finset.range m, offFee f x y) := by
    rw [← Finset.sum_add_distrib]
    simp only [both, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, smul_eq_mul]
  rw [← swap_total m f] at h
  have pos (σ : Equiv.Perm (Fin m)) :
      doubles m f (List.ofFn fun i => (σ i : ℕ)) = oriented f σ := by
    simp only [doubles, getD_ofFn, oriented]
  simp only [pos]
  omega

end HasseCounting.Stack.Det
