import Mathlib.Analysis.MeanInequalities

/- Finite local log-sum inequality used by the selected-level pruning proof. -/
namespace AmbiguityRational

theorem weighted_log_sum
    {ι : Type*} (s : Finset ι) (p a : ι → ℝ)
    (hp : ∀ i ∈ s, 0 < p i) (ha : ∀ i ∈ s, 0 < a i)
    (hP : ∑ i ∈ s, p i = 1) (hA : 0 < ∑ i ∈ s, a i) :
    (∑ i ∈ s, p i * (Real.log (a i) - Real.log (p i))) ≤
      Real.log (∑ i ∈ s, a i) := by
  let A : ℝ := ∑ i ∈ s, a i
  have hA' : 0 < A := hA
  let q : ι → ℝ := fun i => a i / A
  have hq : ∀ i ∈ s, 0 < q i := fun i hi => div_pos (ha i hi) hA'
  have hQ : ∑ i ∈ s, q i = 1 := by
    dsimp [q]
    rw [← Finset.sum_div]
    exact div_self hA'.ne'
  have hterm : ∀ i ∈ s,
      p i * (Real.log (a i) - Real.log (p i) - Real.log A) ≤ q i - p i := by
    intro i hi
    have hp' := hp i hi
    have h := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (hq i hi) hp')) hp'.le
    rw [Real.log_div (hq i hi).ne' hp'.ne'] at h
    have hlog : Real.log (q i) = Real.log (a i) - Real.log A :=
      Real.log_div (ha i hi).ne' hA'.ne'
    rw [hlog] at h
    have hmul : p i * (q i / p i - 1) = q i - p i := by
      field_simp
    rw [hmul] at h
    convert h using 1; ring
  have hh := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, hQ, hP, sub_self] at hh
  have heq :
      (∑ i ∈ s, p i * (Real.log (a i) - Real.log (p i) - Real.log A)) =
      (∑ i ∈ s, p i * (Real.log (a i) - Real.log (p i))) - Real.log A := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib (fun i => p i * Real.log (a i) - p i * Real.log (p i)) (fun i => p i * Real.log A), ← Finset.sum_mul, hP, one_mul]
  rw [heq] at hh
  exact sub_nonpos.mp hh

theorem weighted_log_max
    {ι : Type*} (s : Finset ι) (p a : ι → ℝ) (B : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (ha : ∀ i ∈ s, 0 < a i)
    (hP : ∑ i ∈ s, p i = 1) (hB : ∀ i ∈ s, a i ≤ B) :
    (∑ i ∈ s, p i * Real.log (a i)) ≤ Real.log B := by
  calc
    _ ≤ ∑ i ∈ s, p i * Real.log B :=
      Finset.sum_le_sum (fun i hi =>
        mul_le_mul_of_nonneg_left (Real.log_le_log (ha i hi) (hB i hi)) (hp i hi))
    _ = _ := by rw [← Finset.sum_mul, hP, one_mul]

#print axioms weighted_log_sum
#print axioms weighted_log_max
end AmbiguityRational

namespace RationalTree
open Finset

inductive Tree : Nat → Type
  | leaf : Tree 0
  | node {h : Nat} (k : Nat) (children : Fin (k+1) → Tree h) : Tree (h+1)

def leaves : {h : Nat} → Tree h → ℝ
  | _, .leaf => 1
  | _, .node _ cs => ∑ i, leaves (cs i)

theorem leaves_pos {h : Nat} (T : Tree h) : 0 < leaves T := by
  induction T with
  | leaf => simp [leaves]
  | node k cs ih =>
    exact Finset.sum_pos (fun i _ => ih i) Finset.univ_nonempty

noncomputable def probability {h k : Nat} (cs : Fin (k+1) → Tree h)
    (i : Fin (k+1)) : ℝ := leaves (cs i) / ∑ j, leaves (cs j)

theorem probability_pos {h k : Nat} (cs : Fin (k+1) → Tree h)
    (i : Fin (k+1)) : 0 < probability cs i :=
  div_pos (leaves_pos _) (leaves_pos (.node k cs))

theorem probability_sum {h k : Nat} (cs : Fin (k+1) → Tree h) :
    ∑ i, probability cs i = 1 := by
  simp only [probability, ← Finset.sum_div]
  exact div_self (leaves_pos (.node k cs)).ne'

noncomputable def chosenEntropy : {h : Nat} → Tree h → (Fin h → ℝ) → ℝ
  | _, .leaf, _ => 0
  | _, .node _ cs, w =>
    ∑ i, probability cs i *
      (chosenEntropy (cs i) (fun j => w j.succ) - w 0 * Real.log (probability cs i))

noncomputable def retained : {h : Nat} → Tree h → (Fin h → Bool) → ℝ
  | _, .leaf, _ => 1
  | _, .node _ cs, mask =>
    let v := fun i => retained (cs i) (fun j => mask j.succ)
    if mask 0 then ∑ i, v i
    else (Finset.univ.image v).max' (Finset.univ_nonempty.image v)

theorem retained_pos {h : Nat} (T : Tree h) (mask : Fin h → Bool) :
    0 < retained T mask := by
  induction T with
  | leaf => simp [retained]
  | node k cs ih =>
    rw [retained]
    split
    · exact Finset.sum_pos (fun i _ => ih i _) Finset.univ_nonempty
    · let v := fun i : Fin (k+1) => retained (cs i) (fun j => mask j.succ)
      have hz : v 0 ∈ Finset.univ.image v := Finset.mem_image_of_mem v (Finset.mem_univ 0)
      exact (ih 0 _).trans_le (Finset.le_max' _ _ hz)

theorem all_depth_entropy {h : Nat} (T : Tree h) :
    chosenEntropy T (fun _ => 1) = Real.log (leaves T) := by
  induction T with
  | leaf => simp [chosenEntropy, leaves]
  | node k cs ih =>
    simp only [chosenEntropy, one_mul, ih]
    have hs : ∀ i, Real.log (leaves (cs i)) - Real.log (probability cs i) =
        Real.log (leaves (.node k cs)) := by
      intro i
      change Real.log (leaves (cs i)) -
        Real.log (leaves (cs i) / leaves (.node k cs)) = _
      rw [Real.log_div (leaves_pos _).ne' (leaves_pos _).ne']
      ring
    simp_rw [hs]
    rw [← Finset.sum_mul, probability_sum, one_mul]

end RationalTree

namespace RationalTree

theorem projection_entropy {h : Nat} (T : Tree h) (mask : Fin h → Bool) :
    chosenEntropy T (fun j => if mask j then 1 else 0) ≤ Real.log (retained T mask) := by
  induction T with
  | leaf => simp [chosenEntropy, retained]
  | @node h k cs ih =>
    let p := probability cs
    let w := fun j : Fin h => if mask j.succ then (1:ℝ) else 0
    let a := fun i : Fin (k+1) => retained (cs i) (fun j => mask j.succ)
    have hp : ∀ i ∈ Finset.univ, 0 < p i := fun i _ => probability_pos cs i
    have hP : ∑ i, p i = 1 := probability_sum cs
    have ha : ∀ i ∈ Finset.univ, 0 < a i := fun i _ => retained_pos (cs i) _
    have hle : ∀ i, chosenEntropy (cs i) w ≤ Real.log (a i) :=
      fun i => ih i (fun j => mask j.succ)
    by_cases hm : mask 0 = true
    · simp only [chosenEntropy, retained, hm, ite_true, one_mul]
      calc
        _ ≤ ∑ i, p i * (Real.log (a i) - Real.log (p i)) :=
          Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left
            (sub_le_sub_right (hle i) _) (hp i hi).le)
        _ ≤ Real.log (∑ i, a i) := AmbiguityRational.weighted_log_sum _ _ _ hp ha hP
          (Finset.sum_pos ha Finset.univ_nonempty)
    · have hfalse : mask 0 = false := by cases h : mask 0 <;> simp_all
      simp only [chosenEntropy, retained, hfalse, Bool.false_eq_true, ite_false,
        zero_mul, sub_zero]
      calc
        _ ≤ ∑ i, p i * Real.log (a i) :=
          Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hle i) (hp i hi).le)
        _ ≤ Real.log ((Finset.univ.image a).max' _) :=
          AmbiguityRational.weighted_log_max _ _ _ _ (fun i hi => (hp i hi).le) ha hP
            (fun i hi => Finset.le_max' _ _ (Finset.mem_image_of_mem a hi))

#print axioms leaves_pos
#print axioms all_depth_entropy
#print axioms projection_entropy
end RationalTree

namespace RationalTree

theorem entropy_add {h : Nat} (T : Tree h) (u w : Fin h → ℝ) :
    chosenEntropy T (fun j => u j + w j) = chosenEntropy T u + chosenEntropy T w := by
  induction T with
  | leaf => simp [chosenEntropy]
  | @node h k cs ih =>
    simp only [chosenEntropy]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [ih]
    ring

theorem entropy_smul {h : Nat} (T : Tree h) (c : ℝ) (w : Fin h → ℝ) :
    chosenEntropy T (fun j => c * w j) = c * chosenEntropy T w := by
  induction T with
  | leaf => simp [chosenEntropy]
  | @node h k cs ih =>
    simp only [chosenEntropy]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [ih]
    ring

theorem entropy_zero {h : Nat} (T : Tree h) : chosenEntropy T (fun _ => 0) = 0 := by
  simpa using (entropy_smul T 0 (fun _ => 1))

theorem entropy_sum {h : Nat} (T : Tree h) {ι : Type*}
    (s : Finset ι) (w : ι → Fin h → ℝ) :
    chosenEntropy T (fun j => ∑ i ∈ s, w i j) = ∑ i ∈ s, chosenEntropy T (w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [entropy_zero]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [entropy_add, ih]

/-- Uniform marginals suffice; no assumption about independence of the mask bits. -/
theorem projection_marginal_bound {h : Nat} (T : Tree h) {ι : Type*} (s : Finset ι)
    (p : ι → ℝ) (mask : ι → Fin h → Bool) (α M : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hs : ∑ i ∈ s, p i = 1)
    (hm : ∀ j, (∑ i ∈ s, p i * (if mask i j then 1 else 0)) = α)
    (hM : ∀ i ∈ s, Real.log (retained T (mask i)) ≤ M) :
    α * Real.log (leaves T) ≤ M := by
  calc
    α * Real.log (leaves T) = chosenEntropy T (fun _ => α) := by
      rw [← all_depth_entropy T, ← entropy_smul T]; simp
    _ = chosenEntropy T (fun j => ∑ i ∈ s, p i * (if mask i j then 1 else 0)) := by
      simp_rw [hm]
    _ = ∑ i ∈ s, p i * chosenEntropy T (fun j => if mask i j then 1 else 0) := by
      rw [entropy_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact entropy_smul T (p i) _
    _ ≤ ∑ i ∈ s, p i * M :=
      Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left
        ((projection_entropy T (mask i)).trans (hM i hi)) (hp i hi))
    _ = M := by rw [← Finset.sum_mul, hs, one_mul]

#print axioms projection_marginal_bound
end RationalTree

namespace RationalTree
open Finset

noncomputable def count : {h : Nat} → Tree h → (Fin h → Bool) → ℝ
  | _, .leaf, _ => 2
  | _, .node _ cs, mask =>
    if ∃ j, mask j = true then
      if mask 0 then ∏ i, count (cs i) (fun j => mask j.succ)
      else ∑ i, count (cs i) (fun j => mask j.succ)
    else 2

theorem count_pos {h : Nat} (T : Tree h) (mask : Fin h → Bool) : 0 < count T mask := by
  induction T with
  | leaf => norm_num [count]
  | node k cs ih =>
    rw [count]
    split
    · split
      · exact Finset.prod_pos (fun i _ => ih i _)
      · exact Finset.sum_pos (fun i _ => ih i _) Finset.univ_nonempty
    · norm_num

theorem retain_none {h : Nat} (T : Tree h) (mask : Fin h → Bool)
    (hm : ∀ j, mask j = false) : retained T mask = 1 := by
  induction T with
  | leaf => simp [retained]
  | node k cs ih =>
    have H : ∀ i : Fin (k+1), retained (cs i) (fun j => mask j.succ) = 1 :=
      fun i => ih i _ (fun j => hm j.succ)
    simp only [retained, hm 0, Bool.false_eq_true, ite_false, H]
    apply le_antisymm
    · exact Finset.max'_le _ _ _ (fun y hy => le_of_eq ((Finset.mem_image.mp hy).choose_spec.2.symm))
    · exact Finset.le_max' _ _ (Finset.mem_image_of_mem (fun _ : Fin (k+1) => (1:ℝ)) (Finset.mem_univ 0))

theorem retained_count {h : Nat} (T : Tree h) (mask : Fin h → Bool) :
    Real.log 2 * retained T mask ≤ Real.log (count T mask) := by
  induction T with
  | leaf => simp [count, retained]
  | @node h k cs ih =>
    let m := fun j : Fin h => mask j.succ
    let v := fun i : Fin (k+1) => retained (cs i) m
    let a := fun i : Fin (k+1) => count (cs i) m
    by_cases he : ∃ j, mask j = true
    · by_cases hm : mask 0 = true
      · simp only [count, retained, he, hm, ite_true]
        rw [Real.log_prod (fun i _ => (count_pos (cs i) m).ne'), Finset.mul_sum]
        exact Finset.sum_le_sum (fun i _ => ih i m)
      · have hfalse := Bool.eq_false_of_not_eq_true hm
        simp only [count, retained, he, hfalse, ite_true, Bool.false_eq_true, ite_false]
        have hmem := Finset.max'_mem (Finset.univ.image v) (Finset.univ_nonempty.image v)
        obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hmem
        change Real.log 2 * (Finset.univ.image v).max' _ ≤ Real.log (∑ i, a i)
        rw [← heq]
        exact (ih i m).trans (Real.log_le_log (count_pos (cs i) m)
          (Finset.single_le_sum (fun j _ => (count_pos (cs j) m).le) hi))
    · have h : ∀ j, mask j = false := fun j =>
        Bool.eq_false_of_not_eq_true (fun hj => he ⟨j, hj⟩)
      simp [count, he, retain_none (.node k cs) mask h]

#print axioms retained_count
end RationalTree

namespace RationalTree
open Finset

/-- A tree-count lower bound using any distribution on masks whose depth
marginals equal alpha. In the automaton, F is the sum of counts over masks. -/
theorem count_marginal_bound {h : Nat} (T : Tree h) {ι : Type*} (s : Finset ι)
    (p : ι → ℝ) (mask : ι → Fin h → Bool) (α F : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hs : ∑ i ∈ s, p i = 1)
    (hm : ∀ j, (∑ i ∈ s, p i * (if mask i j then 1 else 0)) = α)
    (hF : ∀ i ∈ s, count T (mask i) ≤ F) :
    α * Real.log (leaves T) ≤ Real.log (Real.log F / Real.log 2) := by
  apply projection_marginal_bound T s p mask α _ hp hs hm
  intro i hi
  apply Real.log_le_log (retained_pos T (mask i))
  apply (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr
  rw [mul_comm]
  exact (retained_count T (mask i)).trans (Real.log_le_log (count_pos T _) (hF i hi))

#print axioms count_marginal_bound
end RationalTree
