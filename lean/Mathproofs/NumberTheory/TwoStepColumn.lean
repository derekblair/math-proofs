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

end TwoStepColumn
