import MathProofs.CubeParity.Core

/-!
# Cubical moments

The two paths across a fully frustrated square have opposite products.
This proves the norm identity for arbitrary integer functions, including
indicators of retained vertices. For the larger class of two-colourings,
the defect in the degree moment counts alternating squares with flags.
-/

namespace CubeParity

variable {ι : Type} [DecidableEq ι] [Fintype ι] {A : Signing ι}

/-- Signed adjacency is self-adjoint with respect to counting measure. -/
theorem adj_inner (A : Signing ι) (f g : Vertex ι → ℤ) :
    (∑ x, g x * adj A f x) = ∑ x, f x * adj A g x := by
  simp_rw [adj, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun x i => f x * (A.edge x i * g (flip i x)))]
  apply Finset.sum_congr rfl
  intro i _
  rw [← sum_flip i (fun x => f x * (A.edge x i * g (flip i x)))]
  apply Finset.sum_congr rfl
  intro x _
  rw [A.symm, flip_flip]
  ring

/-- Along a repeated coordinate we return to the same vertex. All the
remaining length-two paths cancel in pairs under reversal of the axes. -/
theorem Fully.adj_sq (hA : Fully A) (f : Vertex ι → ℤ) (x : Vertex ι) :
    adj A (adj A f) x = (Fintype.card ι : ℤ) * f x := by
  let p (i j : ι) := A.edge x i * (A.edge (flip i x) j * f (flip j (flip i x)))
  have pair (i j : ι) : p i j + p j i = if i = j then 2 * f x else 0 := by
    by_cases h : i = j
    · subst j
      dsimp only [p]
      rw [ite_eq_left rfl, A.symm, flip_flip]
      rcases A.unit x i with hi | hi <;> rw [hi] <;> ring
    · rw [ite_eq_right h]
      dsimp only [p]
      rw [← mul_assoc, ← mul_assoc (A.edge x j), hA x i j h, flip_comm j i]
      ring
  have e : (∑ i, ∑ j, (p i j + p j i)) = (Fintype.card ι : ℤ) * (2 * f x) := by
    simp_rw [pair]
    simp
  simp_rw [Finset.sum_add_distrib] at e
  rw [Finset.sum_comm (f := fun i j => p j i)] at e
  simp_rw [adj, Finset.mul_sum]
  change (∑ i, ∑ j, p i j) = _
  linarith only [e]

/-- The squared norm of the signed adjacency image is the dimension
times the squared norm of the input. -/
theorem Fully.energy (hA : Fully A) (f : Vertex ι → ℤ) :
    (∑ x, adj A f x ^ 2) = (Fintype.card ι : ℤ) * ∑ x, f x ^ 2 := by
  simp only [pow_two]
  rw [adj_inner A f (adj A f), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [hA.adj_sq]
  ring

theorem Fully.degree_sq (hA : Fully A) :
    (∑ x, degree A x ^ 2) = (Fintype.card ι : ℤ) * (2 : ℤ) ^ Fintype.card ι := by
  simpa [adj, degree, Vertex, Fintype.card_fun] using hA.energy (fun _ => 1)

/-- A flag is a choice of corner and an ordered pair of directions.
Each alternating square therefore has eight flags. -/
def altFlag (A : Signing ι) (i j : ι) (x : Vertex ι) : ℤ :=
  if i ≠ j ∧ A.edge x i ≠ A.edge x j ∧ A.edge x i = A.edge (flip j x) i ∧
    A.edge x j = A.edge (flip i x) j then 1 else 0

def alternatingFlags (A : Signing ι) : ℤ := ∑ i, ∑ j, ∑ x, altFlag A i j x

theorem alternatingFlags_nonneg (A : Signing ι) : 0 ≤ alternatingFlags A := by
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  apply Finset.sum_nonneg
  intro x _
  unfold altFlag
  split <;> decide

private theorem four_corners {a b c d : ℤ}
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) (hd : d = 1 ∨ d = -1)
    (hne : ¬(a = b ∧ a = d ∧ a = c)) :
    a * b + a * d + c * b + c * d =
      -4 * (if a ≠ b ∧ a = c ∧ b = d then 1 else 0) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
    simp_all

private theorem Both.coordinate_pair (hA : Both A) (i j : ι) :
    (∑ x, A.edge x i * A.edge x j) + (∑ x, altFlag A i j x) =
      if i = j then (2 : ℤ) ^ Fintype.card ι else 0 := by
  by_cases hij : i = j
  · subst j
    have diag (x : Vertex ι) : A.edge x i * A.edge x i = 1 := by
      rcases A.unit x i with h | h <;> norm_num [h]
    simp [diag, altFlag, Vertex]
  rw [ite_eq_right hij]
  let p (x : Vertex ι) := A.edge x i * A.edge x j
  have sq (x : Vertex ι) :
      p x + p (flip i x) + p (flip j x) + p (flip i (flip j x)) =
        -4 * altFlag A i j x := by
    dsimp only [p]
    rw [A.symm x i, A.symm x j, A.symm (flip j x) i, flip_comm i j x, A.symm (flip i x) j]
    simpa only [altFlag, hij, ne_eq, not_false_eq_true, true_and] using
      four_corners (A.unit x i) (A.unit x j) (A.unit (flip j x) i)
        (A.unit (flip i x) j) (hA x i j hij)
  have e := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => sq x)
  simp only [Finset.sum_add_distrib] at e
  rw [sum_flip j (fun y => p (flip i y)), sum_flip i p, sum_flip j p, ← Finset.mul_sum] at e
  change (∑ x, p x) + _ = 0
  omega

/-- Exact degree moment for a colouring with both colours square-free. -/
theorem Both.degree_sq_add_flags (hA : Both A) :
    (∑ x, degree A x ^ 2) + alternatingFlags A =
      (Fintype.card ι : ℤ) * (2 : ℤ) ^ Fintype.card ι := by
  have exch (i : ι) :
      (∑ x, ∑ j, A.edge x i * A.edge x j) = ∑ j, ∑ x, A.edge x i * A.edge x j :=
    Finset.sum_comm
  simp_rw [degree, pow_two, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  simp_rw [exch]
  unfold alternatingFlags
  rw [← Finset.sum_add_distrib]
  have step (i : ι) : ((∑ j, ∑ x, A.edge x i * A.edge x j) +
      ∑ j, ∑ x, altFlag A i j x) = (2 : ℤ) ^ Fintype.card ι := by
    rw [← Finset.sum_add_distrib]
    simp_rw [hA.coordinate_pair]
    simp
  simp_rw [step]
  simp

theorem degree_mod_two (A : Signing ι) (x : Vertex ι) :
    degree A x % 2 = (Fintype.card ι : ℤ) % 2 := by
  have h (s : Finset ι) : (∑ i ∈ s, A.edge x i) % 2 = (s.card : ℤ) % 2 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
      rcases A.unit x i with h | h <;> omega
  exact h Finset.univ

/-- The parity correction in the degree bound, retaining the full
alternating-square contribution. -/
theorem Both.score_add_flags_le (hA : Both A) {r : ℤ}
    (hp : (Fintype.card ι : ℤ) % 2 ≠ r % 2) :
    2 * r * score A + alternatingFlags A ≤
      ((Fintype.card ι : ℤ) + r ^ 2 - 1) * (2 : ℤ) ^ Fintype.card ι := by
  have h (x : Vertex ι) : 2 * r * degree A x ≤ degree A x ^ 2 + (r ^ 2 - 1) := by
    have hn : degree A x ≠ r := fun he => hp ((degree_mod_two A x).symm.trans (by rw [he]))
    have ht := sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
    nlinarith only [show 1 ≤ (degree A x - r) ^ 2 by omega]
  have e := Finset.sum_le_sum (s := Finset.univ) (fun x _ => h x)
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at e
  have hc : (∑ _x : Vertex ι, (r ^ 2 - 1)) = (2 : ℤ) ^ Fintype.card ι * (r ^ 2 - 1) := by
    simp [Vertex, mul_sub]
  rw [hc] at e
  unfold score
  linarith only [e, hA.degree_sq_add_flags]

theorem Both.score_le (hA : Both A) {r : ℤ} (hp : (Fintype.card ι : ℤ) % 2 ≠ r % 2) :
    2 * r * score A ≤ ((Fintype.card ι : ℤ) + r ^ 2 - 1) * (2 : ℤ) ^ Fintype.card ι :=
  (le_add_of_nonneg_right (alternatingFlags_nonneg A)).trans (hA.score_add_flags_le hp)

/-- Two adjacent allowed signed degrees give exact equality in the
parity bound. -/
theorem Fully.score_eq (hA : Fully A) {r : ℤ} (ht : Two A r) :
    2 * r * score A = ((Fintype.card ι : ℤ) + r ^ 2 - 1) * (2 : ℤ) ^ Fintype.card ι := by
  have point (x : Vertex ι) : 2 * r * degree A x = degree A x ^ 2 + (r ^ 2 - 1) := by
    rcases ht x with h | h <;> rw [h] <;> ring
  unfold score
  rw [Finset.mul_sum]
  simp_rw [point, Finset.sum_add_distrib, hA.degree_sq]
  have hc : (∑ _x : Vertex ι, (r ^ 2 - 1)) = (2 : ℤ) ^ Fintype.card ι * (r ^ 2 - 1) := by
    simp [Vertex, mul_sub]
  rw [hc]
  ring

/-- Equality in the parity bound forces membership in the two allowed levels. -/
theorem Fully.score_eq_iff (hA : Fully A) {r : ℤ}
    (hp : (Fintype.card ι : ℤ) % 2 ≠ r % 2) :
    2 * r * score A = ((Fintype.card ι : ℤ) + r ^ 2 - 1) * (2 : ℤ) ^ Fintype.card ι ↔
      Two A r := by
  refine ⟨?_, hA.score_eq⟩
  intro he
  let gap (x : Vertex ι) := degree A x ^ 2 + (r ^ 2 - 1) - 2 * r * degree A x
  have hg (x) : 0 ≤ gap x := by
    have hn : degree A x ≠ r := fun e => hp ((degree_mod_two A x).symm.trans (by rw [e]))
    have h := sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
    unfold gap
    nlinarith only [show 1 ≤ (degree A x - r) ^ 2 by omega]
  have ht : ∑ x, gap x = 0 := by
    unfold gap
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hA.degree_sq, ← Finset.mul_sum]
    have hc : (∑ _x : Vertex ι, (r ^ 2 - 1)) = (2 : ℤ) ^ Fintype.card ι * (r ^ 2 - 1) := by
      simp [Vertex, mul_sub]
    rw [hc]
    unfold score at he
    linarith only [he]
  intro x
  have hx := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hg y)).mp ht x (Finset.mem_univ _)
  unfold gap at hx
  have e : (degree A x - r) ^ 2 = 1 := by linarith only [hx]
  rcases sq_eq_one_iff.mp e with h|h <;> omega

end CubeParity
