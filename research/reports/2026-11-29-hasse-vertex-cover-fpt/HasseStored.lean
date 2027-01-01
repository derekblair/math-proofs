import HasseSamples

/-! A recursion invariant for exact coefficients in the materialized
arrays. The bound covers zero and overshoot cells as well as the
value of every admissible recursive call. -/
namespace HasseCounting
open CoMoMRecursiveEvaluator CoMoMActualStep CoMoMActualLoop CoMoMSquareSystem
open CoMoMGenericMinors CoMoMRecursiveGeneric CoMoMCoefficientGrowth
open VertexCoverMoments GapTupleCoefficients

variable {K : Type} [Fintype K] [DecidableEq K] {R M n r : ℕ}

structure Ready (R M n : ℕ) (r : ℕ) (D : K → Alphabet r → ℚ)
    (m : K → ℕ) (p : Alphabet r →₀ ℤ) : Prop where
  dim : r ≤ R
  generic : Admissible r D
  entries : Entries D (entrySize R M n)
  positive : ∀ k, m k ≠ 0
  copies : (∑ i, m i) + r ≤ M + R
  limit : Within p n

theorem ready_sample (hr : r ≤ R) (hm : Fintype.card K ≤ M)
    (a : K → Alphabet r → Bool) (N : Pop (Alphabet r)) (t : ℚ)
    (ht : t ∈ recursiveGoodSamples r (matrix a) (integerMatrix (serial K)
      (serial (Alphabet r))) (populationDegree N)) :
    Ready R M (populationDegree N) r
      (perturb (matrix a) (integerMatrix (serial K) (serial (Alphabet r))) t)
      (fun _ => 1) (signed N) := by
  refine ⟨hr,(recursiveGoodSample_properties _ _ _ _ _ ht).2,
    sample_entries hr hm a _ _ ht,by simp,?_,?_⟩
  · simpa using Nat.add_le_add hm hr
  · intro j
    simp only [signed,Finsupp.mapRange_apply,Int.toNat_natCast]
    exact Finset.single_le_sum (f := fun i => N i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

theorem Ready.value {D : K → Alphabet r → ℚ} {m : K → ℕ} {p : Alphabet r →₀ ℤ}
    (h : Ready R M n r D m p) :
    ∃ x : ℕ, x < 2^bitBudget R M n ∧ (batch r D m p).value = x := by
  rw [batch_exact,evaluate_exact r D h.generic m h.positive]
  exact normalized_size h.dim h.entries m p
    (by have := h.copies; omega) h.limit

section Children
variable {D : K → Alphabet (r+1) → ℚ} {m : K → ℕ} {p : Alphabet (r+1) →₀ ℤ}

theorem Ready.child (h : Ready R M n (r+1) D m p)
    (a : Alphabet r → ℕ) (b : K → ℕ) (pos : ∀ i, b i ≠ 0)
    (sz : (∑ i, b i) ≤ (∑ i, m i)+1) :
    Ready R M n r (inactiveD D) b (inactiveTarget (fun i => p (Sum.inl i)) a) := by
  have g := h.generic
  rw [Admissible] at g
  exact ⟨Nat.le_of_succ_le h.dim,g.2,inactive_entries h.entries,pos,
    by have := h.copies; omega,within_child (J := Alphabet r) h.limit a⟩

theorem Ready.scalar (h : Ready R M n (r+1) D m p) :
    Ready R M n r (inactiveD D) m (inactiveTarget (fun i => p (Sum.inl i)) 0) :=
  h.child _ _ h.positive (Nat.le_succ _)

theorem Ready.cell (h : Ready R M n (r+1) D m p) (u : Unknown (Alphabet r) K) :
    Ready R M n r (inactiveD D) (bump m u.1)
      (inactiveTarget (fun i => p (Sum.inl i)) u.2.val) := by
  apply h.child _ _ _ (bump_sum _ _).le
  intro i
  by_cases e : i = u.1
  · subst i; simp [bump]
  · simpa [bump,e] using h.positive i

theorem Ready.stored (h : Ready R M n (r+1) D m p) (s : ℕ) (hs : s ≤ n)
    (u : Unknown (Alphabet r) K) :
    ∃ x : ℕ, x < 2^bitBudget R M n ∧
      update D m (fun i => p (Sum.inl i))
        (fun j => (batch r (inactiveD D) (bump m j.1)
          (inactiveTarget (fun i => p (Sum.inl i)) j.2.val)).value) s u = x := by
  let N := fun i : Alphabet r => p (Sum.inl i)
  have g := h.generic
  rw [Admissible] at g
  have eq (v : ℕ) :
      update D m N (fun j => (batch r (inactiveD D) (bump m j.1)
        (inactiveTarget N j.2.val)).value) v = repArray D m N v := by
    induction v with
    | zero =>
      erw [update,← baseArray_exact]
      funext j
      rw [batch_exact,evaluate_exact r _ g.2 _ (h.cell j).positive]
      rfl
    | succ v ih =>
      erw [update.eq_2 (J := Alphabet r) D m N,ih]
      exact solve_actual_step D m N v h.positive g.1
  erw [eq,repArray]
  apply normalized_size h.dim h.entries
  · rw [bump_sum]
    have := h.copies
    omega
  · intro j
    change Coord (Alphabet r) at j
    cases j with
    | inl i =>
      have a := h.limit (Sum.inl i)
      change (target N s u.2.val (Sum.inl i)).toNat ≤ n
      rw [target_inactive]
      unfold N
      omega
    | inr j =>
      change (target N s u.2.val (Sum.inr j)).toNat ≤ n
      rw [target_active _ _ _ j,Int.toNat_natCast]
      exact hs

end Children
end HasseCounting
