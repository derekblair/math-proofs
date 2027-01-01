import MathProofs.HasseJump.Contraction

/-! # Signed cancellation by removing batches of sources -/
namespace HasseJump
open Finset HasseTreedepth
open scoped Classical

variable {X : Type*}

theorem batch_signs {s : Finset X} (hs : s.Nonempty) :
    ∑ a ∈ s.powerset.erase ∅, (-1 : ℤ) ^ (a.card + 1) = 1 := by
  have z : ∑ a ∈ s.powerset, (-1 : ℤ) ^ a.card = 0 := by
    simpa [hs.ne_empty] using (prod_one_add (f := fun _ : X => (-1 : ℤ)) s).symm
  rw [← sum_erase_add _ _ (show ∅ ∈ s.powerset by simp)] at z
  simp only [card_empty, pow_zero] at z
  simp only [pow_succ, mul_neg_one, sum_neg_distrib]
  omega

/-- A branch is a sequence of nonempty source batches. Each batch contributes
one sign change in addition to one per removed vertex. -/
noncomputable def signedBatches (R : X → X → Prop) : ℕ → Finset X → ℤ
  | 0, s => if s = ∅ then 1 else 0
  | k + 1, s => if s = ∅ then 1 else
      ∑ a ∈ (minimals R s).powerset.erase ∅,
        (-1 : ℤ) ^ (a.card + 1) * signedBatches R k (s \ a)

def rankableOn (R : X → X → Prop) (s : Finset X) : Prop :=
  ∃ f : X → ℕ, ∀ x ∈ s, ∀ y ∈ s, R x y → f x < f y

private theorem remove_sources {R : X → X → Prop} {s a : Finset X}
    (ha : a ⊆ minimals R s) : rankableOn R (s \ a) ↔ rankableOn R s := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun x => if x ∈ a then 0 else f x + 1, fun x hx y hy e => ?_⟩
    have ny : y ∉ a := fun h => (mem_minimals.mp (ha h)).2 x hx e
    simp only [ny, ite_false]
    split
    · exact Nat.succ_pos _
    · next nx => exact Nat.succ_lt_succ (hf x (mem_sdiff.mpr ⟨hx,nx⟩) y
        (mem_sdiff.mpr ⟨hy,ny⟩) e)
  · rintro ⟨f, hf⟩
    exact ⟨f, fun x hx y hy => hf x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1⟩

theorem signedBatches_eq (R : X → X → Prop) (k : ℕ) (s : Finset X) (hk : s.card ≤ k) :
    signedBatches R k s = if rankableOn R s then 1 else 0 := by
  induction k generalizing s with
  | zero =>
    have : s = ∅ := card_eq_zero.mp (by omega)
    simp [this, signedBatches, rankableOn]
  | succ k ih =>
    rw [signedBatches]
    split
    · next e => simp [e, rankableOn]
    · next ne =>
      have h (a : Finset X) (ha : a ∈ (minimals R s).powerset.erase ∅) :
          signedBatches R k (s \ a) = if rankableOn R s then 1 else 0 := by
        obtain ⟨na, ma⟩ := mem_erase.mp ha
        have sub := mem_powerset.mp ma
        have lt := card_lt_card (sdiff_ssubset (sub.trans (minimals_subset s))
          (nonempty_iff_ne_empty.mpr na))
        rw [ih _ (by omega), remove_sources sub]
      simp_rw [sum_congr rfl (fun a ha => congrArg
        (fun z => (-1 : ℤ) ^ (a.card + 1) * z) (h a ha))]
      by_cases r : rankableOn R s
      · simp only [r, ite_true, mul_one]
        apply batch_signs
        obtain ⟨f, hf⟩ := r
        obtain ⟨x, hx, m⟩ := exists_min_image s f (nonempty_iff_ne_empty.mpr ne)
        exact ⟨x, mem_minimals.mpr ⟨hx, fun y hy e => (m y hy).not_gt (hf y hy x hx e)⟩⟩
      · simp [r]

variable [Finite X]

noncomputable def blockSum (cov S : X → X → Bool) : ℤ := by
  letI : Finite (Block S) := Finite.of_surjective (blockOf S) Quot.exists_rep
  letI := Fintype.ofFinite (Block S)
  exact signedBatches (blockEdge cov S) (Fintype.card (Block S)) univ

theorem blockSum_eq {cov S : X → X → Bool}
    (sub : ∀ x y, S x y = true → cov x y = true) (ho : OutOk S) (hi : InOk S) :
    blockSum cov S = if Feasible cov S then 1 else 0 := by
  let : Finite (Block S) := Finite.of_surjective (blockOf S) Quot.exists_rep
  unfold blockSum
  rw [signedBatches_eq _ _ _ (by simp)]
  simp only [Feasible, and_iff_right sub, ho, hi, labels_iff_block_dag sub, dag_iff_rank,
    rankableOn, mem_univ, forall_const, true_and]

/-- Degree and containment are checked before summing. A family can be
restricted to a particular size, weight, or prescribed decisions. -/
noncomputable def contribution (cov S : X → X → Bool) : ℤ :=
  if (∀ x y, S x y = true → cov x y = true) ∧ OutOk S ∧ InOk S then blockSum cov S else 0

theorem signed_count (cov : X → X → Bool) (family : Finset (X → X → Bool)) :
    ∑ S ∈ family, contribution cov S = ((family.filter (Feasible cov)).card : ℤ) := by
  rw [← sum_boole]
  apply sum_congr rfl
  intro S _
  unfold contribution
  split
  · next h => exact blockSum_eq h.1 h.2.1 h.2.2
  · next h =>
      have hn : ¬ Feasible cov S := fun f => h ⟨f.1, f.2.1, f.2.2.1⟩
      simp [hn]

end HasseJump
