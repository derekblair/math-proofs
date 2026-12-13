import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathProofs.FranklHeightSixRestrictions.Normalized

/-!
# Rank-by-rank exterior marginal propagation and conditional linear family-size bound

Port of `research/reports/2026-11-29-frankl-height-six/frankl-height-six-linear-20-propagation.lean`
to the repository Lean 4.35 / Mathlib pin:
- `propagate_rank_caps` / `conditional_linear_family_bound` (`n ≥ 1,800,000`),
- `propagate_sharp_rank_caps` / `conditional_sharper_linear_family_bound` (`n ≥ 749,620`):
  conditional `|F| ≤ 40 * |U|` from the universal rank-three plane cap and exterior coverage.
-/

namespace FranklHeightSixRestrictions

open Finset

section LinearPropagation
variable {α : Type*} [DecidableEq α]

theorem rank_four_container_count
    (F : Finset (Finset α)) (hc : InterClosed F) (r : Finset α → ℕ)
    (mono : ∀ ⦃A B⦄, A ∈ F → B ∈ F → A ⊂ B → r A < r B)
    (top : ∀ A ∈ F, r A ≤ 5)
    {U C : Finset α} (hU : ∀ A ∈ F, A ⊆ U)
    (hC : C ∈ F) (hr : 4 ≤ r C) (hn : C.Nonempty) :
    occurs F C ≤ U.card := by
  have bound := card_fiber_le_of_rank_four F (F.filter (C ⊆ ·)) hc r mono top
    hC hr (E := U \ C) (by
      intro A hA
      have ha := Finset.mem_filter.mp hA
      refine ⟨ha.1,ha.2,?_⟩
      intro x hx
      have h := Finset.mem_sdiff.mp hx
      exact Finset.mem_sdiff.mpr ⟨hU A ha.1 h.1,h.2⟩)
  unfold occurs
  have c := Finset.card_sdiff_add_card_eq_card (hU C hC)
  have pos := Finset.card_pos.mpr hn
  omega

theorem rank_marginal
    (F : Finset (Finset α)) {U E X : Finset α}
    (_hU : ∀ A ∈ F, A ⊆ U) (hE : E ⊆ U)
    (freq : ∀ x ∈ U, F.card ≤ 2 * pointOccurs F x)
    (b : ℕ) (trace : ∀ A ∈ F, ¬ X ⊆ A → (E ∩ (X ∩ A)).card ≤ b) :
    (E ∩ X).card * F.card ≤
      2 * ((E ∩ X).card * occurs F X + b * (F.filter (fun A => ¬ X ⊆ A)).card) := by
  classical
  let K := E ∩ X
  have low : K.card * F.card ≤ 2 * ∑ A ∈ F, (K ∩ A).card := by
    rw [← point_double_count, Finset.mul_sum]
    have h := Finset.sum_le_sum (s := K) (fun x hx => freq x (hE (Finset.mem_inter.mp hx).1))
    simpa using h
  have high : (∑ A ∈ F, (K ∩ A).card) ≤
      K.card * occurs F X + b * (F.filter (fun A => ¬ X ⊆ A)).card := by
    calc
      _ ≤ ∑ A ∈ F, ((if X ⊆ A then K.card else 0) +
                      (if ¬ X ⊆ A then b else 0)) := by
        apply Finset.sum_le_sum
        intro A hA
        by_cases ha : X ⊆ A
        · simpa [ha] using Finset.card_le_card (Finset.inter_subset_left (s₁ := K) (s₂ := A))
        · simpa [ha,K,Finset.inter_assoc] using trace A hA ha
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
          Finset.sum_const, Finset.sum_const, nsmul_eq_mul,nsmul_eq_mul]
        simp [occurs,Nat.mul_comm]
  exact low.trans (Nat.mul_le_mul_left 2 high)

theorem five_times_of_marginal {h f g b z : ℕ}
    (sz : z + g = f) (fg : 0 < f) (hg : 8*g ≤ 3*f)
    (marg : h*f ≤ 2*(h*g + b*z)) : h ≤ 5*b := by
  have sz' : (z:ℝ) + g = f := by exact_mod_cast sz
  have hfg : (0:ℝ) < f := by exact_mod_cast fg
  have hg' : 8*(g:ℝ) ≤ 3*f := by exact_mod_cast hg
  have hm : (h:ℝ)*f ≤ 2*(h*g + b*z) := by exact_mod_cast marg
  by_contra hn
  have h' : (5:ℝ)*b < h := by exact_mod_cast (Nat.lt_of_not_ge hn)
  have hpos : (0:ℝ) < f - 2*(g:ℝ) := by linarith
  have hm' := mul_pos (sub_pos.mpr h') hpos
  have mul₁ := mul_nonneg (show (0:ℝ) ≤ b by positivity) (sub_nonneg.mpr hg')
  have mul₂ := mul_nonneg (show (0:ℝ) ≤ b by positivity) (sub_nonneg.mpr sz'.le)
  have e₁ : (b:ℝ)*f = b*z + b*g := by rw [← sz']; ring
  nlinarith

theorem three_times_of_marginal {h f g b z : ℕ}
    (sz : z + g = f) (fg : 0 < f) (hg : 4*g ≤ f)
    (marg : h*f ≤ 2*(h*g + b*z)) : h ≤ 3*b := by
  have sz' : (z:ℝ) + g = f := by exact_mod_cast sz
  have hfg : (0:ℝ) < f := by exact_mod_cast fg
  have hg' : 4*(g:ℝ) ≤ f := by exact_mod_cast hg
  have hm : (h:ℝ)*f ≤ 2*(h*g + b*z) := by exact_mod_cast marg
  by_contra hn
  have h' : (3:ℝ)*b < h := by exact_mod_cast (Nat.lt_of_not_ge hn)
  have hpos : (0:ℝ) < f - 2*(g:ℝ) := by linarith
  have hm' := mul_pos (sub_pos.mpr h') hpos
  have mul₁ := mul_nonneg (show (0:ℝ) ≤ b by positivity) (sub_nonneg.mpr hg')
  have e₁ : (b:ℝ)*f = b*z + b*g := by rw [← sz']; ring
  nlinarith

theorem exterior_average
    (F : Finset (Finset α)) (E : Finset α) (hF : F.Nonempty)
    (freq : ∀ x ∈ E, F.card ≤ 2 * pointOccurs F x)
    (C : ℕ) (bound : ∀ A ∈ F, (E ∩ A).card ≤ C) :
    E.card ≤ 2*C := by
  have hl : E.card * F.card ≤ 2 * ∑ A ∈ F, (E ∩ A).card := by
    rw [← point_double_count,Finset.mul_sum]
    simpa using Finset.sum_le_sum (s := E) freq
  have hu : (∑ A ∈ F, (E ∩ A).card) ≤ C * F.card := by
    simpa [Nat.mul_comm] using Finset.sum_le_sum (s := F) bound
  have h := hl.trans (Nat.mul_le_mul_left 2 hu)
  rw [← Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right h (Finset.card_pos.mpr hF)

theorem base_rank_two
    (F : Finset (Finset α)) (r : Finset α → ℕ) (E : Finset α)
    (mono : ∀ ⦃A B⦄, A ∈ F → B ∈ F → A ⊂ B → r A < r B)
    (h0 : ∅ ∈ F)
    (rank_one : ∀ A ∈ F, r A = 1 → A.card ≤ 1)
    (exclude_long : ∀ A ∈ F, r A = 2 → 2001 ≤ A.card → Disjoint E A) :
    ∀ A ∈ F, r A ≤ 2 → (E ∩ A).card ≤ 2000 := by
  intro A hA hr
  by_cases hs : A.card ≤ 2000
  · exact (Finset.card_le_card Finset.inter_subset_right).trans hs
  have hn : A.Nonempty := Finset.card_pos.mp (by omega)
  have hlt := mono h0 hA (Finset.empty_ssubset.mpr hn)
  have hr2 : r A = 2 := by
    by_contra hh
    have h1 : r A = 1 := by omega
    have hsz := rank_one A hA h1
    omega
  simp [Finset.disjoint_iff_inter_eq_empty.mp (exclude_long A hA hr2 (by omega))]

theorem propagate_rank_caps
    (F : Finset (Finset α)) (U E : Finset α) (r : Finset α → ℕ)
    (hc : InterClosed F)
    (mono : ∀ ⦃A B⦄, A ∈ F → B ∈ F → A ⊂ B → r A < r B)
    (top : ∀ A ∈ F, r A ≤ 5)
    (hU : ∀ A ∈ F, A ⊆ U) (h0 : ∅ ∈ F) (_hnU : U ∉ F) (hE : E ⊆ U)
    (freq : ∀ x ∈ U, F.card ≤ 2*pointOccurs F x)
    (plane_cap : ∀ A ∈ F, r A = 3 → 3 ≤ A.card → 10*occurs F A ≤ 3*F.card+22*U.card)
    (hbig : 40*U.card < F.card)
    (base : ∀ A ∈ F, r A ≤ 2 → (E ∩ A).card ≤ 2000) :
    (∀ A ∈ F, r A ≤ 3 → (E ∩ A).card ≤ 10000) ∧
    (∀ A ∈ F, r A ≤ 4 → (E ∩ A).card ≤ 30000) ∧
    (∀ A ∈ F, (E ∩ A).card ≤ 90000) := by
  classical
  have ff : 0 < F.card := Finset.card_pos.mpr ⟨∅,h0⟩
  have size (A : Finset α) : (F.filter (fun B => ¬ A ⊆ B)).card + occurs F A = F.card := by
    simpa [occurs,Nat.add_comm] using filter_partition F (A ⊆ ·)
  have inherit {A B : Finset α} (hA : A ∈ F) (hB : B ∈ F) (hn : ¬ A ⊆ B) :
      r (A ∩ B) < r A := by
    apply mono (hc hA hB) hA
    exact Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.inter_subset_left, fun eq => hn (eq ▸ Finset.inter_subset_right)⟩
  have high (A : Finset α) (ha : A ∈ F) (hr : 4 ≤ r A) (hn : A.Nonempty) :
      4*occurs F A ≤ F.card := by
    have hb := rank_four_container_count F hc r mono top hU ha hr hn
    omega
  have three : ∀ A ∈ F, r A ≤ 3 → (E ∩ A).card ≤ 10000 := by
    intro A ha hr
    by_cases hp : r A ≤ 2
    · exact (base A ha hp).trans (by decide)
    by_cases hs : 3 ≤ A.card
    · have rr : r A = 3 := by omega
      have cap := plane_cap A ha rr hs
      have hg : 8*occurs F A ≤ 3*F.card := by omega
      have marg := rank_marginal F hU hE freq 2000 (X := A)
        (fun B hb hn => base _ (hc ha hb) (by have := inherit ha hb hn; omega))
      exact five_times_of_marginal (size A) ff hg marg
    · exact (Finset.card_le_card Finset.inter_subset_right).trans (by omega)
  have four : ∀ A ∈ F, r A ≤ 4 → (E ∩ A).card ≤ 30000 := by
    intro A ha hr
    by_cases hp : r A ≤ 3
    · exact (three A ha hp).trans (by decide)
    by_cases hn : A.Nonempty
    · have marg := rank_marginal F hU hE freq 10000 (X := A)
        (fun B hb hnb => three _ (hc ha hb) (by have := inherit ha hb hnb; omega))
      exact three_times_of_marginal (size A) ff (high A ha (by omega) hn) marg
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  refine ⟨three,four,?_⟩
  intro A ha
  by_cases hr : r A ≤ 4
  · exact (four A ha hr).trans (by decide)
  by_cases hn : A.Nonempty
  · have hcr := top A ha
    have marg := rank_marginal F hU hE freq 30000 (X := A)
      (fun B hb hnb => four _ (hc ha hb) (by have := inherit ha hb hnb; omega))
    exact three_times_of_marginal (size A) ff (high A ha (by omega) hn) marg
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

theorem conditional_linear_family_bound
    (F : Finset (Finset α)) (U E : Finset α) (r : Finset α → ℕ)
    (hc : InterClosed F)
    (mono : ∀ ⦃A B⦄, A ∈ F → B ∈ F → A ⊂ B → r A < r B)
    (top : ∀ A ∈ F, r A ≤ 5)
    (hU : ∀ A ∈ F, A ⊆ U) (h0 : ∅ ∈ F) (_hnU : U ∉ F) (hE : E ⊆ U)
    (freq : ∀ x ∈ U, F.card ≤ 2*pointOccurs F x)
    (plane_cap : ∀ A ∈ F, r A = 3 → 3 ≤ A.card → 10*occurs F A ≤ 3*F.card+22*U.card)
    (rank_one : ∀ A ∈ F, r A = 1 → A.card ≤ 1)
    (exclude_long : ∀ A ∈ F, r A = 2 → 2001 ≤ A.card → Disjoint E A)
    (nlarge : 1800000 ≤ U.card)
    (density_when_large : 40*U.card < F.card → U.card < 10*E.card) :
    F.card ≤ 40 * U.card := by
  by_contra h
  have hbig := Nat.lt_of_not_ge h
  have base := base_rank_two F r E mono h0 rank_one exclude_long
  have hprop := (propagate_rank_caps F U E r hc mono top hU h0 _hnU hE freq plane_cap hbig base).2.2
  have ecap := exterior_average F E ⟨∅,h0⟩ (fun x hx => freq x (hE hx)) 90000 hprop
  have dens := density_when_large hbig
  omega


theorem rank_three_sharp_marginal {h f g b z : ℕ}
    (sz : z + g = f) (fg : 0 < f) (hg : 200*g ≤ 71*f)
    (marg : h*f ≤ 2*(h*g + b*z)) : 29*h ≤ 129*b := by
  have sz' : (z:ℝ) + g = f := by exact_mod_cast sz
  have hfg : (0:ℝ) < f := by exact_mod_cast fg
  have hg' : 200*(g:ℝ) ≤ 71*f := by exact_mod_cast hg
  have hm : (h:ℝ)*f ≤ 2*(h*g + b*z) := by exact_mod_cast marg
  by_contra hn
  have h' : (129:ℝ)*b < 29*h := by exact_mod_cast (Nat.lt_of_not_ge hn)
  have hpos : (0:ℝ) < f - 2*(g:ℝ) := by linarith
  have hm' := mul_pos (sub_pos.mpr h') hpos
  have mul₁ := mul_nonneg (show (0:ℝ) ≤ b by positivity) (sub_nonneg.mpr hg')
  have e₁ : (b:ℝ)*f = b*z + b*g := by rw [← sz']; ring
  nlinarith

theorem rank_high_sharp_marginal {h f g b z : ℕ}
    (sz : z + g = f) (fg : 0 < f) (hg : 40*g ≤ f)
    (marg : h*f ≤ 2*(h*g + b*z)) : 19*h ≤ 39*b := by
  have sz' : (z:ℝ) + g = f := by exact_mod_cast sz
  have hfg : (0:ℝ) < f := by exact_mod_cast fg
  have hg' : 40*(g:ℝ) ≤ f := by exact_mod_cast hg
  have hm : (h:ℝ)*f ≤ 2*(h*g + b*z) := by exact_mod_cast marg
  by_contra hn
  have h' : (39:ℝ)*b < 19*h := by exact_mod_cast (Nat.lt_of_not_ge hn)
  have hpos : (0:ℝ) < f - 2*(g:ℝ) := by linarith
  have hm' := mul_pos (sub_pos.mpr h') hpos
  have mul₁ := mul_nonneg (show (0:ℝ) ≤ b by positivity) (sub_nonneg.mpr hg')
  have e₁ : (b:ℝ)*f = b*z + b*g := by rw [← sz']; ring
  nlinarith

theorem propagate_sharp_rank_caps
    (F : Finset (Finset α)) (U E : Finset α) (r : Finset α → ℕ)
    (hc : InterClosed F)
    (mono : ∀ ⦃A B⦄, A ∈ F → B ∈ F → A ⊂ B → r A < r B)
    (top : ∀ A ∈ F, r A ≤ 5)
    (hU : ∀ A ∈ F, A ⊆ U) (h0 : ∅ ∈ F) (_hnU : U ∉ F) (hE : E ⊆ U)
    (freq : ∀ x ∈ U, F.card ≤ 2*pointOccurs F x)
    (plane_cap : ∀ A ∈ F, r A = 3 → 3 ≤ A.card → 10*occurs F A ≤ 3*F.card+22*U.card)
    (hbig : 40*U.card < F.card)
    (base : ∀ A ∈ F, r A ≤ 2 → (E ∩ A).card ≤ 2000) :
    (∀ A ∈ F, r A ≤ 3 → (E ∩ A).card ≤ 8896) ∧
    (∀ A ∈ F, r A ≤ 4 → (E ∩ A).card ≤ 18260) ∧
    (∀ A ∈ F, (E ∩ A).card ≤ 37481) := by
  classical
  have ff : 0 < F.card := Finset.card_pos.mpr ⟨∅,h0⟩
  have size (A : Finset α) : (F.filter (fun B => ¬ A ⊆ B)).card + occurs F A = F.card := by
    simpa [occurs,Nat.add_comm] using filter_partition F (A ⊆ ·)
  have inherit {A B : Finset α} (hA : A ∈ F) (hB : B ∈ F) (hn : ¬ A ⊆ B) :
      r (A ∩ B) < r A := by
    apply mono (hc hA hB) hA
    exact Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.inter_subset_left, fun eq => hn (eq ▸ Finset.inter_subset_right)⟩
  have high (A : Finset α) (ha : A ∈ F) (hr : 4 ≤ r A) (hn : A.Nonempty) :
      40*occurs F A ≤ F.card := by
    have hb := rank_four_container_count F hc r mono top hU ha hr hn
    omega
  have three : ∀ A ∈ F, r A ≤ 3 → (E ∩ A).card ≤ 8896 := by
    intro A ha hr
    by_cases hp : r A ≤ 2
    · exact (base A ha hp).trans (by decide)
    by_cases hs : 3 ≤ A.card
    · have rr : r A = 3 := by omega
      have cap := plane_cap A ha rr hs
      have hg : 200*occurs F A ≤ 71*F.card := by omega
      have marg := rank_marginal F hU hE freq 2000 (X := A)
        (fun B hb hn => base _ (hc ha hb) (by have := inherit ha hb hn; omega))
      have hn := rank_three_sharp_marginal (size A) ff hg marg
      omega
    · exact (Finset.card_le_card Finset.inter_subset_right).trans (by omega)
  have four : ∀ A ∈ F, r A ≤ 4 → (E ∩ A).card ≤ 18260 := by
    intro A ha hr
    by_cases hp : r A ≤ 3
    · exact (three A ha hp).trans (by decide)
    by_cases hn : A.Nonempty
    · have marg := rank_marginal F hU hE freq 8896 (X := A)
        (fun B hb hnb => three _ (hc ha hb) (by have := inherit ha hb hnb; omega))
      have hcap := rank_high_sharp_marginal (size A) ff (high A ha (by omega) hn) marg
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  refine ⟨three,four,?_⟩
  intro A ha
  by_cases hr : r A ≤ 4
  · exact (four A ha hr).trans (by decide)
  by_cases hn : A.Nonempty
  · have hcr := top A ha
    have marg := rank_marginal F hU hE freq 18260 (X := A)
      (fun B hb hnb => four _ (hc ha hb) (by have := inherit ha hb hnb; omega))
    have hcap := rank_high_sharp_marginal (size A) ff (high A ha (by omega) hn) marg
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

theorem conditional_sharper_linear_family_bound
    (F : Finset (Finset α)) (U E : Finset α) (r : Finset α → ℕ)
    (hc : InterClosed F)
    (mono : ∀ ⦃A B⦄, A ∈ F → B ∈ F → A ⊂ B → r A < r B)
    (top : ∀ A ∈ F, r A ≤ 5)
    (hU : ∀ A ∈ F, A ⊆ U) (h0 : ∅ ∈ F) (_hnU : U ∉ F) (hE : E ⊆ U)
    (freq : ∀ x ∈ U, F.card ≤ 2*pointOccurs F x)
    (plane_cap : ∀ A ∈ F, r A = 3 → 3 ≤ A.card → 10*occurs F A ≤ 3*F.card+22*U.card)
    (rank_one : ∀ A ∈ F, r A = 1 → A.card ≤ 1)
    (exclude_long : ∀ A ∈ F, r A = 2 → 2001 ≤ A.card → Disjoint E A)
    (nlarge : 749620 ≤ U.card)
    (density_when_large : 40*U.card < F.card → U.card < 10*E.card) :
    F.card ≤ 40 * U.card := by
  by_contra h
  have hbig := Nat.lt_of_not_ge h
  have base := base_rank_two F r E mono h0 rank_one exclude_long
  have hprop := (propagate_sharp_rank_caps F U E r hc mono top hU h0 _hnU hE freq plane_cap hbig base).2.2
  have ecap := exterior_average F E ⟨∅,h0⟩ (fun x hx => freq x (hE hx)) 37481 hprop
  have dens := density_when_large hbig
  omega


end LinearPropagation

end FranklHeightSixRestrictions
