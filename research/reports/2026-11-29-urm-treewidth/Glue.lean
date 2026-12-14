import Mathlib

namespace URMGlue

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
      obtain ⟨y, hay, hyb⟩ := exists_between hab
      exact ⟨y,
        fun t ht => (hf.monotoneOn (Ls t ht).1 (Ls a ha).1 (Finset.le_max' L t ht)).trans_lt hay,
        fun t ht => hyb.trans_le (hf.monotoneOn (Rs b hb).1 (Rs t ht).1 (Finset.min'_le R t ht))⟩
    · let a := L.max' hL
      have ha := Finset.max'_mem L hL
      refine ⟨f a + 1, ?_, ?_⟩
      · intro t ht
        exact (hf.monotoneOn (Ls t ht).1 (Ls a ha).1 (Finset.le_max' L t ht)).trans_lt (by linarith)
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
  · exact False.elim ((lt_irrefl _ ) hab)
  · rw [hEq hb']; simpa [g] using hyR b (Finset.mem_filter.mpr ⟨hb', hab⟩)
  · rw [hEq ha']; simpa [g] using hyL a (Finset.mem_filter.mpr ⟨ha', hab⟩)
  · rw [hEq ha', hEq hb']; exact hf ha' hb' hab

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
    exact (compat _ (hrep x hx).1 _ (hrep y hy).1).2 (by rwa [(hrep x hx).2, (hrep y hy).2])
  obtain ⟨H, heq, hm⟩ := extendFinite S T F hF
  have anchor : ∀ x ∈ A ∩ B, H (g x) = f x := by
    intro x hx
    have hxg : g x ∈ S := Finset.mem_image.mpr ⟨x, hx, rfl⟩
    rw [heq hxg]
    simp only [F, dite_eq_left hxg]
    have h := hrep (g x) hxg
    exact le_antisymm
      (le_of_not_gt (fun hn => (lt_irrefl _ ) (h.2 ▸ (compat x hx _ h.1).1 hn)))
      (le_of_not_gt (fun hn => (lt_irrefl _ ) (h.2 ▸ (compat _ h.1 x hx).1 hn)))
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

#print axioms glue
end URMGlue
