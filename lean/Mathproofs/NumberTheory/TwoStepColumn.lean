import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Two-step columns

A column contains one integer in each residue class modulo a prime. Moving by a
fixed nonzero residue permutes the column in a single cycle. We keep its actual
integer differences, including their signs, until the final cost comparison.
-/

open Finset

namespace TwoStepColumn

variable {p : ℕ} {E : Finset ℤ} {σ s : ℤ}

/-- Exactly one representative of each integer residue. -/
def Complete (p : ℕ) (E : Finset ℤ) : Prop :=
  E.card = p ∧ ∀ r : ℤ, ∃! x, x ∈ E ∧ (p : ℤ) ∣ x - r

/-- Signed differences of all eligible ordered pairs, independent of any enumeration. -/
def diffs (p : ℕ) (σ : ℤ) (E : Finset ℤ) : Finset ℤ :=
  ((E ×ˢ E).filter fun z => (p : ℤ) ∣ z.2 - z.1 - σ).image fun z => z.2 - z.1

/-- The progression of length p with spacing s, starting at zero. -/
def ap (p : ℕ) (s : ℤ) : Finset ℤ :=
  (range p).image fun i : ℕ => s * (i : ℤ)

theorem mem_diffs {d : ℤ} :
    d ∈ diffs p σ E ↔ (p : ℤ) ∣ d - σ ∧ ∃ x ∈ E, ∃ y ∈ E, y - x = d := by
  constructor
  · intro hd
    obtain ⟨⟨x, y⟩, h, rfl⟩ := mem_image.mp hd
    obtain ⟨hxy, hc⟩ := mem_filter.mp h
    exact ⟨hc, x, (mem_product.mp hxy).1, y, (mem_product.mp hxy).2, rfl⟩
  · rintro ⟨hc, x, hx, y, hy, rfl⟩
    exact mem_image.mpr ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, hc⟩, rfl⟩

noncomputable def rep (h : Complete p E) (r : ℤ) : ℤ :=
  (h.2 r).choose

theorem rep_spec (h : Complete p E) (r : ℤ) :
    rep h r ∈ E ∧ (p : ℤ) ∣ rep h r - r :=
  (h.2 r).choose_spec.1

theorem rep_eq (h : Complete p E) {r x : ℤ} (hx : x ∈ E) (hr : (p : ℤ) ∣ x - r) :
    rep h r = x :=
  (h.2 r).unique (rep_spec h r) ⟨hx, hr⟩

/-- Displacement at a starting element. Filtering E by this function counts starts. -/
noncomputable def step (h : Complete p E) (σ x : ℤ) : ℤ :=
  rep h (x + σ) - x

theorem step_image (h : Complete p E) (σ : ℤ) : E.image (step h σ) = diffs p σ E := by
  ext d
  rw [mem_diffs]
  constructor
  · intro hd
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
    obtain ⟨hy, hc⟩ := rep_spec h (x + σ)
    exact ⟨by simpa only [step, sub_add_eq_sub_sub] using hc, x, hx, _, hy, rfl⟩
  · rintro ⟨hc, x, hx, y, hy, rfl⟩
    refine mem_image.mpr ⟨x, hx, ?_⟩
    unfold step
    rw [rep_eq h hy (by rwa [sub_add_eq_sub_sub])]

private theorem cancel (hp : p.Prime) (hs : ¬ (p : ℤ) ∣ s) {a : ℤ}
    (hd : (p : ℤ) ∣ s * a) : (p : ℤ) ∣ a := by
  have hprime : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  exact (hprime.dvd_or_dvd hd).resolve_left hs

private theorem short_multiple {d : ℤ} (hd : (p : ℤ) ∣ d)
    (lo : -(p : ℤ) < d) (hi : d < p) : d = 0 :=
  Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)

/-- A single traversal enumerates the column, including the closing step to zero. -/
theorem cycle_image (hp : p.Prime) (h : Complete p E) (hz : 0 ∈ E)
    (hσ : 0 < σ) (hσp : σ < p) :
    ∃ x : ℕ → ℤ, x 0 = 0 ∧ x p = 0 ∧ Set.InjOn x ↑(range p) ∧
      (range p).image x = E ∧ ∀ i, step h σ (x i) = x (i + 1) - x i := by
  let x := fun i : ℕ => rep h (σ * (i : ℤ))
  have spec (i : ℕ) : x i ∈ E ∧ (p : ℤ) ∣ x i - σ * i := rep_spec h _
  have hinj : Set.InjOn x ↑(range p) := by
    intro i hi j hj hij
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have hd := dvd_sub (spec j).2 (spec i).2
    rw [hij, sub_sub_sub_cancel_left, ← mul_sub] at hd
    have hc := cancel hp (fun hdiv => (Int.le_of_dvd hσ hdiv).not_gt hσp) hd
    have := short_multiple hc (by omega) (by omega)
    omega
  refine ⟨x, rep_eq h hz (by simp), rep_eq h hz (by simp), hinj, ?_, ?_⟩
  · apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨i, _, rfl⟩ := mem_image.mp ha
      exact (spec i).1
    · rw [card_image_of_injOn hinj, card_range, h.1]
  · intro i
    unfold step
    congr 1
    apply rep_eq h (spec _).1
    convert dvd_sub (spec (i + 1)).2 (spec i).2 using 1
    push_cast
    ring

theorem sum_steps (hp : p.Prime) (h : Complete p E) (hz : 0 ∈ E)
    (hσ : 0 < σ) (hσp : σ < p) : ∑ a ∈ E, step h σ a = 0 := by
  obtain ⟨x, hx, hxp, hinj, he, hd⟩ := cycle_image hp h hz hσ hσp
  calc
    _ = ∑ a ∈ (range p).image x, step h σ a := sum_congr he.symm (fun _ _ => rfl)
    _ = ∑ i ∈ range p, (x (i + 1) - x i) := by rw [sum_image hinj]; simp only [hd]
    _ = 0 := by rw [sum_range_sub, hx, hxp, sub_zero]

/-- The two displacements and their frequencies on the original column. -/
structure Split (h : Complete p E) (σ s : ℤ) (k : ℕ) : Prop where
  pos : 0 < s
  unit : ¬ (p : ℤ) ∣ s
  kpos : 0 < k
  klt : k < p
  values : diffs p σ E = {-s * k, s * ((p : ℤ) - k)}
  upper : (E.filter fun a => step h σ a = s * ((p : ℤ) - k)).card = k
  lower : (E.filter fun a => step h σ a = -s * k).card = p - k

private theorem ordered_pair {D : Finset ℤ} (hd : D.card = 2) :
    ∃ L U : ℤ, L < U ∧ D = {L, U} := by
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hd
  rcases hab.lt_or_gt with h | h
  · exact ⟨a, b, h, rfl⟩
  · exact ⟨b, a, h, pair_comm _ _⟩

/-- T1. Both steps are congruent to σ. Summing the upper-step indicator
therefore determines both steps without any coprimality assumption on the counts. -/
theorem split_steps (hp : p.Prime) (h : Complete p E) (hz : 0 ∈ E)
    (hσ : 0 < σ) (hσp : σ < p) (ht : (diffs p σ E).card = 2) :
    ∃ s : ℤ, ∃ k : ℕ, Split h σ s k := by
  obtain ⟨L, U, hlu, hD⟩ := ordered_pair ht
  have hL : L ∈ diffs p σ E := by rw [hD]; simp
  have hU : U ∈ diffs p σ E := by rw [hD]; simp
  have hl := (mem_diffs.mp hL).1
  have hu := (mem_diffs.mp hU).1
  have hd : (p : ℤ) ∣ U - L := by
    simpa only [sub_sub_sub_cancel_right] using dvd_sub hu hl
  obtain ⟨s, hs⟩ := hd
  have hP : 0 < (p : ℤ) := by exact_mod_cast hp.pos
  have hpos : 0 < s := pos_of_mul_pos_right (hs ▸ sub_pos.mpr hlu) hP.le
  let d := step h σ
  let k := (E.filter fun a => d a = U).card
  have either (a : ℤ) (ha : a ∈ E) : d a = L ∨ d a = U := by
    have hm : d a ∈ E.image (step h σ) := mem_image_of_mem _ ha
    rw [step_image, hD, mem_insert, mem_singleton] at hm
    exact hm
  have counts : k + (E.filter fun a => d a = L).card = p := by
    have heq : (E.filter fun a => d a = L) = E.filter fun a => ¬ d a = U := by
      apply filter_congr
      intro a ha
      rcases either a ha with he | he <;> simp [he, hlu.ne, hlu.ne']
    unfold k
    rw [heq, card_filter_add_card_filter_not, h.1]
  rw [← step_image h σ] at hL hU
  obtain ⟨a, ha, haL⟩ := mem_image.mp hL
  obtain ⟨b, hb, hbU⟩ := mem_image.mp hU
  have hk : 0 < k := card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, hbU⟩⟩
  have hlpos : 0 < (E.filter fun x => d x = L).card :=
    card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, haL⟩⟩
  have hsum : (p : ℤ) * L + (U - L) * k = 0 := by
    calc
      _ = ∑ a ∈ E, (L + (U - L) * (if d a = U then (1 : ℤ) else 0)) := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, h.1, ← mul_sum, sum_boole]
      _ = ∑ a ∈ E, step h σ a := by
        apply sum_congr rfl
        intro a ha
        change _ = d a
        rcases either a ha with he | he <;> simp [he, hlu.ne]
      _ = 0 := sum_steps hp h hz hσ hσp
  rw [hs] at hsum
  have hzero : (p : ℤ) * (L + s * k) = 0 := by linear_combination hsum
  have hlow : L = -s * k := by
    have := (mul_eq_zero.mp hzero).resolve_left hP.ne'
    rw [neg_mul]
    omega
  have hhigh : U = s * ((p : ℤ) - k) := by linear_combination hs + hlow
  have hunit : ¬ (p : ℤ) ∣ s := by
    intro hdiv
    have hdl : (p : ℤ) ∣ L := hlow.symm ▸ dvd_mul_of_dvd_left (dvd_neg.mpr hdiv) _
    have hdσ : (p : ℤ) ∣ σ := by simpa using dvd_sub hdl hl
    exact (Int.le_of_dvd hσ hdσ).not_gt hσp
  refine ⟨s, k, hpos, hunit, hk, by omega, ?_, ?_, ?_⟩
  · rw [← hlow, ← hhigh, hD]
  · rw [← hhigh]
  · rw [← hlow]
    change (E.filter fun a => d a = L).card = p - k
    omega

variable {k : ℕ} {F : Finset ℤ}

/-- Distinct residues and the right size suffice for completeness. -/
private theorem complete_of_distinct (hp : 0 < p) (hc : F.card = p)
    (hd : ∀ a ∈ F, ∀ b ∈ F, (p : ℤ) ∣ a - b → a = b) :
    Complete p F := by
  have hP : 0 < (p : ℤ) := by exact_mod_cast hp
  let rem := fun x : ℤ => x % (p : ℤ)
  have hr (x : ℤ) : rem x ∈ Ico 0 (p : ℤ) :=
    mem_Ico.mpr ⟨Int.emod_nonneg _ hP.ne', Int.emod_lt_of_pos _ hP⟩
  have hinj : Set.InjOn rem ↑F := by
    intro a ha b hb hab
    exact hd a ha b hb (Int.modEq_iff_dvd.mp (show b ≡ a [ZMOD (p : ℤ)] from hab.symm))
  have hall : F.image rem = Ico 0 (p : ℤ) := by
    apply eq_of_subset_of_card_le
    · intro r hmem
      obtain ⟨x, _, rfl⟩ := mem_image.mp hmem
      exact hr x
    · rw [card_image_of_injOn hinj, hc, Int.card_Ico]
      simp
  refine ⟨hc, fun r => ?_⟩
  obtain ⟨a, ha, he⟩ := mem_image.mp (hall.symm ▸ hr r : rem r ∈ F.image rem)
  have har : (p : ℤ) ∣ a - r :=
    Int.modEq_iff_dvd.mp (show r ≡ a [ZMOD (p : ℤ)] from he.symm)
  refine ⟨a, ⟨ha, har⟩, fun b hb => hd b hb.1 a ha ?_⟩
  simpa only [sub_sub_sub_cancel_right] using dvd_sub hb.2 har

/-- T2, first part. Propagate divisibility from zero along the cycle. -/
theorem dvd_column (hp : p.Prime) (h : Complete p E) (hz : 0 ∈ E)
    (hσ : 0 < σ) (hσp : σ < p) (hs : Split h σ s k) :
    ∀ a ∈ E, s ∣ a := by
  obtain ⟨x, hx, _, _, he, hd⟩ := cycle_image hp h hz hσ hσp
  have hdiv (i : ℕ) (hi : i ≤ p) : s ∣ x i := by
    induction i with
    | zero => rw [hx]; exact dvd_zero _
    | succ i ih =>
      have hm : x i ∈ E := he ▸ mem_image_of_mem x (mem_range.mpr (by omega : i < p))
      have hv : step h σ (x i) ∈ E.image (step h σ) := mem_image_of_mem _ hm
      rw [step_image, hs.values, mem_insert, mem_singleton] at hv
      have hstep : s ∣ x (i + 1) - x i := by
        rw [← hd]
        rcases hv with hv | hv
        · rw [hv, neg_mul]
          exact dvd_neg.mpr (dvd_mul_right _ _)
        · rw [hv]
          exact dvd_mul_right _ _
      simpa only [sub_add_cancel] using dvd_add hstep (ih (by omega))
  intro a ha
  rw [← he] at ha
  obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
  exact hdiv i (mem_range.mp hi).le

/-- T2, second part. Division and multiplication are inverse on the two columns. -/
theorem scale_column (hp : p.Prime) (h : Complete p E) (hn : ∀ a ∈ E, 0 ≤ a)
    (hs : 0 < s) (hd : ∀ a ∈ E, s ∣ a) :
    ∃ F : Finset ℤ, F = E.image (· / s) ∧ Complete p F ∧
      (∀ b ∈ F, 0 ≤ b) ∧ E = F.image (s * ·) := by
  let F := E.image (· / s)
  have hinv (a : ℤ) (ha : a ∈ E) : s * (a / s) = a := by
    rw [mul_comm, Int.ediv_mul_cancel (hd a ha)]
  have mul_mem (b : ℤ) (hb : b ∈ F) : s * b ∈ E := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    rwa [hinv a ha]
  have hcard : F.card = p := by
    unfold F
    rw [card_image_of_injOn, h.1]
    intro a ha b hb hab
    exact (hinv a ha).symm.trans ((congrArg (s * ·) hab).trans (hinv b hb))
  refine ⟨F, rfl, complete_of_distinct hp.pos hcard ?_, ?_, ?_⟩
  · intro a ha b hb hab
    apply mul_left_cancel₀ hs.ne'
    apply (h.2 (s * b)).unique
    · refine ⟨mul_mem a ha, ?_⟩
      rw [← mul_sub]
      exact dvd_mul_of_dvd_right hab _
    · exact ⟨mul_mem b hb, by simp⟩
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    exact Int.ediv_nonneg (hn a ha) hs.le
  · ext a
    constructor
    · intro ha
      exact mem_image.mpr ⟨a / s, mem_image_of_mem _ ha, hinv a ha⟩
    · intro ha
      obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
      exact mul_mem b hb

end TwoStepColumn
