import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith

/-!
# Finite Weak-Order Gluing over `ℚ`

Formalizes the finite weak-order extension and gluing lemmas over `ℚ` (from PR #145's
`URMGlue`) together with direct `Fin`-level specialization lemmas used in the DP soundness
proof (`extend_fin_strictMono` and `rescale_fin_strictMono`):
1. `extendFinite`: any strictly monotone map on a finite set `S ⊂ ℚ` extends to a strictly
   monotone map on `S ∪ T` for any finite `T ⊂ ℚ`.
2. `glue`: two weak orders `f, g : V → ℚ` agreeing on `A ∩ B` glue to a single global
   `h : V → ℚ` equal to `f` on `A` and order-equivalent to `g` on `B`.
3. `extend_fin_strictMono`: lifts a strictly monotone realization `φ₁ : Fin L₁ → ℚ` through
   any strictly monotone level injection `ι : Fin L₁ → Fin L₂` to `φ₂ : Fin L₂ → ℚ` with
   `φ₂ ∘ ι = φ₁`.
4. `rescale_fin_strictMono`: rescales any finite rational range `Q ∪ image φ` strictly
   monotonically so that `φ i` lands at `(ι i).val : ℚ` for every `i : Fin L₁`.
-/

namespace URMTreewidth

open Finset

private theorem oneStep (S : Finset ℚ) (f : ℚ → ℚ)
    (hf : StrictMonoOn f (↑S : Set ℚ)) (x : ℚ) :
    ∃ g : ℚ → ℚ, Set.EqOn g f ↑S ∧ StrictMonoOn g (↑(insert x S) : Set ℚ) := by
  classical
  by_cases hx : x ∈ S
  · exact ⟨f, fun _ _ => rfl, by simpa [Finset.insert_eq_of_mem hx] using hf⟩
  let L := S.filter (· < x)
  let R := S.filter (x < ·)
  have Ls : ∀ a ∈ L, a ∈ S ∧ a < x := fun a ha => Finset.mem_filter.mp ha
  have Rs : ∀ a ∈ R, a ∈ S ∧ x < a := fun a ha => Finset.mem_filter.mp ha
  have choosePoint : ∃ y : ℚ, (∀ a ∈ L, f a < y) ∧ (∀ b ∈ R, y < f b) := by
    by_cases hL : L.Nonempty <;> by_cases hR : R.Nonempty
    · let a := L.max' hL
      let b := R.min' hR
      have ha := Finset.max'_mem L hL
      have hb := Finset.min'_mem R hR
      have hab : f a < f b := hf (Ls a ha).1 (Rs b hb).1 ((Ls a ha).2.trans (Rs b hb).2)
      let y := (f a + f b) / 2
      have hay : f a < y := by dsimp [y]; linarith
      have hyb : y < f b := by dsimp [y]; linarith
      exact ⟨y,
        fun t ht => (hf.monotoneOn (Ls t ht).1 (Ls a ha).1 (Finset.le_max' L t ht)).trans_lt hay,
        fun t ht =>
          hyb.trans_le (hf.monotoneOn (Rs b hb).1 (Rs t ht).1 (Finset.min'_le R t ht))⟩
    · let a := L.max' hL
      have ha := Finset.max'_mem L hL
      refine ⟨f a + 1, ?_, ?_⟩
      · intro t ht
        exact (hf.monotoneOn (Ls t ht).1 (Ls a ha).1
          (Finset.le_max' L t ht)).trans_lt (by linarith)
      · exact fun t ht => False.elim (hR ⟨t, ht⟩)
    · let b := R.min' hR
      have hb := Finset.min'_mem R hR
      refine ⟨f b - 1, ?_, ?_⟩
      · exact fun t ht => False.elim (hL ⟨t, ht⟩)
      · intro t ht
        exact (show f b - 1 < f b by linarith).trans_le
          (hf.monotoneOn (Rs b hb).1 (Rs t ht).1 (Finset.min'_le R t ht))
    · exact ⟨0, fun t ht => False.elim (hL ⟨t, ht⟩), fun t ht => False.elim (hR ⟨t, ht⟩)⟩
  obtain ⟨y, hyL, hyR⟩ := choosePoint
  let g : ℚ → ℚ := fun z => if z = x then y else f z
  have hEq : Set.EqOn g f ↑S := by
    intro z hz
    have hzx : z ≠ x := fun e => hx (e ▸ hz)
    simp [g, hzx]
  refine ⟨g, hEq, ?_⟩
  intro a ha b hb hab
  have ha' : a = x ∨ a ∈ S := Finset.mem_insert.mp ha
  have hb' : b = x ∨ b ∈ S := Finset.mem_insert.mp hb
  rcases ha' with rfl | ha' <;> rcases hb' with rfl | hb'
  · exact False.elim ((lt_irrefl _) hab)
  · rw [hEq hb']; simpa [g] using hyR b (Finset.mem_filter.mpr ⟨hb', hab⟩)
  · rw [hEq ha']; simpa [g] using hyL a (Finset.mem_filter.mpr ⟨ha', hab⟩)
  · rw [hEq ha', hEq hb']; exact hf ha' hb' hab

/-- Any strictly monotone function on a finite set `S ⊂ ℚ` extends to a strictly monotone
function on `S ∪ T` for any finite `T ⊂ ℚ`. -/
theorem extendFinite (S T : Finset ℚ) (f : ℚ → ℚ)
    (hf : StrictMonoOn f (↑S : Set ℚ)) :
    ∃ g : ℚ → ℚ, Set.EqOn g f ↑S ∧ StrictMonoOn g (↑(S ∪ T) : Set ℚ) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨f, fun _ _ => rfl, by simpa using hf⟩
  | @insert a T ha ih =>
    obtain ⟨g, heq, hmono⟩ := ih
    obtain ⟨h, heq', hmono'⟩ := oneStep (S ∪ T) g hmono a
    have hun : insert a (S ∪ T) = S ∪ insert a T := by
      ext x; simp
    exact ⟨h, (heq'.mono (by intro x hx; exact Finset.mem_union_left T hx)).trans heq,
      hun ▸ hmono'⟩

/-- **Finite Weak-Order Gluing**: two rational weak orders `f` on `A` and `g` on `B` that
induce the same strict order on `A ∩ B` glue to a single global weak order `h : V → ℚ`
agreeing pointwise with `f` on `A` and order-equivalent to `g` on `B`. -/
theorem glue {V : Type*} [DecidableEq V] (A B : Finset V) (f g : V → ℚ)
    (compat : ∀ x ∈ A ∩ B, ∀ y ∈ A ∩ B, f x < f y ↔ g x < g y) :
    ∃ h : V → ℚ, Set.EqOn h f ↑A ∧
      ∀ x ∈ B, ∀ y ∈ B, h x < h y ↔ g x < g y := by
  classical
  let S := (A ∩ B).image g
  let T := B.image g
  let rep : ∀ t : ℚ, t ∈ S → V := fun t ht => Classical.choose (Finset.mem_image.mp ht)
  have hrep (t : ℚ) (ht : t ∈ S) : rep t ht ∈ A ∩ B ∧ g (rep t ht) = t :=
    Classical.choose_spec (Finset.mem_image.mp ht)
  let F : ℚ → ℚ := fun t => if ht : t ∈ S then f (rep t ht) else 0
  have hF : StrictMonoOn F (↑S : Set ℚ) := by
    intro x hx y hy hxy
    change x ∈ S at hx
    change y ∈ S at hy
    simp only [F, dite_eq_left hx, dite_eq_left hy]
    exact (compat _ (hrep x hx).1 _ (hrep y hy).1).2
      (by rwa [(hrep x hx).2, (hrep y hy).2])
  obtain ⟨H, heq, hm⟩ := extendFinite S T F hF
  have anchor : ∀ x ∈ A ∩ B, H (g x) = f x := by
    intro x hx
    have hxg : g x ∈ S := Finset.mem_image.mpr ⟨x, hx, rfl⟩
    rw [heq hxg]
    simp only [F, dite_eq_left hxg]
    have h := hrep (g x) hxg
    exact le_antisymm
      (le_of_not_gt (fun hn => (lt_irrefl _) (h.2 ▸ (compat x hx _ h.1).1 hn)))
      (le_of_not_gt (fun hn => (lt_irrefl _) (h.2 ▸ (compat _ h.1 x hx).1 hn)))
  let h : V → ℚ := fun x => if x ∈ A then f x else H (g x)
  have hon : ∀ x ∈ B, h x = H (g x) := by
    intro x hx
    by_cases ha : x ∈ A
    · simpa [h, ha] using (anchor x (Finset.mem_inter.mpr ⟨ha, hx⟩)).symm
    · simp [h, ha]
  refine ⟨h, ?_, ?_⟩
  · intro x hx; simp [h, show x ∈ A from hx]
  · intro x hx y hy
    rw [hon x hx, hon y hy]
    have hx' : g x ∈ S ∪ T := Finset.mem_union_right S (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    have hy' : g y ∈ S ∪ T := Finset.mem_union_right S (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
    exact hm.lt_iff_lt hx' hy'

/-- Lifts a strictly monotone rational embedding `φ₁ : Fin L₁ → ℚ` through a strictly
monotone level injection `ι : Fin L₁ → Fin L₂` to a strictly monotone `φ₂ : Fin L₂ → ℚ`
satisfying `φ₂ (ι i) = φ₁ i`. -/
theorem extend_fin_strictMono {L₁ L₂ : ℕ} {ι : Fin L₁ → Fin L₂} (hι : StrictMono ι)
    {φ₁ : Fin L₁ → ℚ} (hφ₁ : StrictMono φ₁) :
    ∃ φ₂ : Fin L₂ → ℚ, StrictMono φ₂ ∧ ∀ i : Fin L₁, φ₂ (ι i) = φ₁ i := by
  classical
  let toQ : Fin L₂ → ℚ := fun j => (j.val : ℚ)
  have htoQ : StrictMono toQ := fun a b hab => by
    dsimp [toQ]; exact_mod_cast hab
  let S : Finset ℚ := Finset.univ.image (fun i : Fin L₁ => toQ (ι i))
  let T : Finset ℚ := Finset.univ.image toQ
  let f : ℚ → ℚ := fun q =>
    if h : q ∈ S then φ₁ (Classical.choose (mem_image.1 h)) else 0
  have hf_val : ∀ i : Fin L₁, f (toQ (ι i)) = φ₁ i := by
    intro i
    have hmem : toQ (ι i) ∈ S := mem_image_of_mem _ (mem_univ i)
    simp only [f, dite_eq_left hmem]
    have hspec := (Classical.choose_spec (mem_image.1 hmem)).2
    have heq : Classical.choose (mem_image.1 hmem) = i :=
      hι.injective (htoQ.injective hspec)
    rw [heq]
  have hf : StrictMonoOn f (↑S : Set ℚ) := by
    intro x hx y hy hxy
    obtain ⟨i, _, rfl⟩ := mem_image.1 hx
    obtain ⟨j, _, rfl⟩ := mem_image.1 hy
    rw [hf_val i, hf_val j]
    exact hφ₁ ((htoQ.comp hι).lt_iff_lt.1 hxy)
  obtain ⟨H, heq, hmono⟩ := extendFinite S T f hf
  refine ⟨fun j => H (toQ j), ?_, ?_⟩
  · intro a b hab
    exact hmono (mem_union_right S (mem_image_of_mem _ (mem_univ a)))
      (mem_union_right S (mem_image_of_mem _ (mem_univ b))) (htoQ hab)
  · intro i
    have hmem : toQ (ι i) ∈ S := mem_image_of_mem _ (mem_univ i)
    exact (heq hmem).trans (hf_val i)

/-- Strictly monotonically rescales a finite rational set `Q ∪ image φ` so that every
`φ i` maps to `((ι i).val : ℚ)`. Used to align two subtrees at a DP join node. -/
theorem rescale_fin_strictMono {L₁ L₂ : ℕ} (Q : Finset ℚ)
    {φ : Fin L₁ → ℚ} (hφ : StrictMono φ) {ι : Fin L₁ → Fin L₂} (hι : StrictMono ι) :
    ∃ H : ℚ → ℚ, StrictMonoOn H (↑(Finset.univ.image φ ∪ Q) : Set ℚ) ∧
      ∀ i : Fin L₁, H (φ i) = ((ι i).val : ℚ) := by
  classical
  let S : Finset ℚ := Finset.univ.image φ
  let f : ℚ → ℚ := fun q =>
    if h : q ∈ S then ((ι (Classical.choose (mem_image.1 h))).val : ℚ) else 0
  have hf_val : ∀ i : Fin L₁, f (φ i) = ((ι i).val : ℚ) := by
    intro i
    have hmem : φ i ∈ S := mem_image_of_mem _ (mem_univ i)
    simp only [f, dite_eq_left hmem]
    have hspec := (Classical.choose_spec (mem_image.1 hmem)).2
    have heq : Classical.choose (mem_image.1 hmem) = i := hφ.injective hspec
    rw [heq]
  have hf : StrictMonoOn f (↑S : Set ℚ) := by
    intro x hx y hy hxy
    obtain ⟨i, _, rfl⟩ := mem_image.1 hx
    obtain ⟨j, _, rfl⟩ := mem_image.1 hy
    rw [hf_val i, hf_val j]
    exact_mod_cast hι (hφ.lt_iff_lt.1 hxy)
  obtain ⟨H, heq, hmono⟩ := extendFinite S Q f hf
  exact ⟨H, hmono, fun i => by rw [heq (mem_image_of_mem _ (mem_univ i)), hf_val i]⟩

end URMTreewidth
