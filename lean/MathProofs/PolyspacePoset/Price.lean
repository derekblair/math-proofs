import MathProofs.PolyspacePoset.Residual

/-! From the weighted subset identity to the second price for a full
outer sweep. Both prices count the same recursive work. -/

namespace PolyspacePoset

open Finset

variable {α : Type*} [DecidableEq α] [PartialOrder α] [DecidableLT α]
variable {V U P I : Finset α} {M : List (α × α)} {d : ℕ}

private theorem savings {c u v k l : ℕ} (h : l ≤ k + v) :
    (4:ℚ)^c * (2/3)^k ≤ 3^(c+(v+u)) *
      ((4/3)^(c+(v+u)) * (2/3)^l * (1/4)^u) := by
  have le : (2/3:ℚ)^k * (1/4)^v ≤ (2/3)^l := calc
    _ ≤ (2/3:ℚ)^k * (2/3)^v :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)
    _ ≤ _ := by
      rw [← pow_add]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  rw [← mul_assoc,← mul_assoc,← mul_pow,show (3:ℚ)*(4/3) = 4 by norm_num,
    pow_add, pow_add (4:ℚ) v]
  calc
    _ = 4^c * ((2/3:ℚ)^k * ((4*(1/4:ℚ))^v * (4*(1/4:ℚ))^u)) := by norm_num
    _ = 4^c * (4^v * 4^u) * ((2/3:ℚ)^k * (1/4)^v) * (1/4)^u := by
      rw [mul_pow,mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le (by positivity)) (by positivity)

theorem price_le_mass (hi : Ideal (V ∪ U) I d) (hm : Matching V M) (dis : Disjoint V U) :
    potential (core I).card (keep (core I) M) ≤ 3^d * mass U M I := by
  have ok : respects U I := by
    rintro x hx ⟨y,hy,lt⟩
    exact hi.down y hy x (mem_union_right _ hx) lt
  have sub : maxima I ⊆ V ∪ U := (filter_subset _ _).trans hi.sub
  have eq : maxima I ∩ V ∪ maxima I ∩ U = maxima I := by
    ext x
    simp only [mem_union,mem_inter]
    exact ⟨fun e => e.elim And.left And.left,fun h =>
      (mem_union.mp (sub h)).elim (fun a => .inl ⟨h,a⟩) (fun a => .inr ⟨h,a⟩)⟩
  have hdis : Disjoint (maxima I ∩ V) (maxima I ∩ U) :=
    dis.mono inter_subset_right inter_subset_right
  have parts : (maxima I ∩ V).card + (maxima I ∩ U).card = (maxima I).card :=
    (card_union_of_disjoint hdis).symm.trans (congrArg Finset.card eq)
  rw [mass,ite_eq_left ok,hm.ideal_weight false hi subset_union_left,← hi.size]
  have bal := core_balance I
  rw [← parts] at bal
  rw [← bal]
  exact savings (hm.lost I)

theorem mass_sum (hm : Matching V M) (hu : independent U) (dis : Disjoint V U)
    (size : V.card = 2*M.length) :
    (∑ I ∈ (V ∪ U).powerset, mass U M I) =
      (4/3 : ℚ)^U.card * (95/27 : ℚ)^M.length := by
  rw [unmatched_sum hm hu dis,hm.tilt false (4/3) (95/147) (by norm_num),size,
    pow_mul,← mul_pow]
  norm_num

theorem outer_B {xs : List α} (hn : xs.Nodup) (hp : V ∪ U ⊆ xs.toFinset)
    (hm : Matching V M) (hu : independent U) (dis : Disjoint V U)
    (size : V.card = 2*M.length) (d : ℕ) :
    outerWork xs (V ∪ U) d ≤ overhead d * 3^d *
      ((4/3 : ℚ)^U.card * (95/27 : ℚ)^M.length) := by
  rw [← mass_sum hm hu dis size,mul_sum]
  calc
    _ ≤ ∑ I ∈ ideals (V ∪ U) d, overhead d * 3^d * mass U M I := by
      refine sum_le_sum fun I hi => ?_
      have h := mem_ideals.mp hi
      have sub : core I ⊆ xs.toFinset := sdiff_subset.trans (h.sub.trans hp)
      have le : (core I).card ≤ d := by have := (core_balance I).trans h.size; omega
      apply (work_bound hn sub (hm.restrict (core I)) _ _).trans
      rw [mul_assoc]
      exact mul_le_mul (overhead_mono le) (price_le_mass h hm dis)
        (by unfold potential discount; positivity) (by unfold overhead; positivity)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun _ h => mem_powerset.mpr (mem_ideals.mp h).sub)
      fun _ _ _ => mul_nonneg (by unfold overhead; positivity) (mass_nonneg ..)

end PolyspacePoset
