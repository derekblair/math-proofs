import Mathlib
open Finset
namespace NearPacking

theorem preservation {V : Type} [Fintype V] [DecidableEq V]
    (k : ℕ) (N : V → V → Prop) (C : V → Prop)
    (f : V → Fin (k+1)) (mark : Fin (k+1) → V)
    (markDom : ∀ (i : Fin (k+1)), i ≠ 0 → ∀ x, N x (mark i) ↔ f x = i)
    (markLabel : ∀ (i : Fin (k+1)), i ≠ 0 → f (mark i) = i)
    (clique : ∀ x y, C x → C y → N x y)
    (leafNoNew : ∀ x y, f x ≠ 0 → ¬ C y → f x = f y → N x y)
    (noCenterToZero : ∀ x y, ¬ C x → f x ≠ 0 → f y = 0 → ¬ N x y)
    (nonemptyZero : ∃ v, f v = 0)
    (oldNoSmall : ∀ D : Finset V, D.card ≤ k → ¬ (∀ y, ∃ x ∈ D, N x y))
    (D : Finset V) (hD : D.card ≤ k) :
    ¬ (∀ y, ∃ x ∈ D, N x y ∨ f x = f y) := by
  classical
  intro dom
  have covers : ∀ i : Fin (k+1), i ≠ 0 → i ∈ D.image f := by
    intro i hi
    obtain ⟨x,hx,hh⟩ := dom (mark i)
    apply Finset.mem_image.mpr
    exact ⟨x,hx,hh.elim ((markDom i hi x).mp) (fun h => h.trans (markLabel i hi))⟩
  have zeroNot : 0 ∉ D.image f := by
    intro hz
    have all : (Finset.univ : Finset (Fin (k+1))) ⊆ D.image f := by
      intro i hi
      by_cases h : i = 0
      · simpa [h] using hz
      · exact covers i h
    have h1 := Finset.card_le_card all
    have h2 := Finset.card_image_le (s:=D) (f:=f)
    simp at h1
    omega
  have fne : ∀ x ∈ D, f x ≠ 0 := by
    intro x hx hz
    exact zeroNot (Finset.mem_image.mpr ⟨x,hx,hz⟩)
  by_cases hc : ∃ x ∈ D, C x
  · obtain ⟨c,hcD,hcC⟩ := hc
    apply oldNoSmall D hD
    intro y
    by_cases hy : C y
    · exact ⟨c,hcD,clique c y hcC hy⟩
    · obtain ⟨x,hx,hh⟩ := dom y
      exact ⟨x,hx,hh.elim id (leafNoNew x y (fne x hx) hy)⟩
  · obtain ⟨v,hv⟩ := nonemptyZero
    obtain ⟨x,hx,hh⟩ := dom v
    have hn : ¬ C x := fun h => hc ⟨x,hx,h⟩
    exact hh.elim (noCenterToZero x v hn (fne x hx) hv) (fun h => fne x hx (h.trans hv))



theorem splitCriterion {V : Type} [Fintype V] [DecidableEq V]
    (k : ℕ) (N : V → V → Prop) (C : V → Prop)
    (mark : Fin (k+1) → V)
    (refl : ∀ x, N x x)
    (symm : ∀ x y, N x y → N y x)
    (clique : ∀ x y, C x → C y → N x y)
    (indep : ∀ x y, ¬ C x → ¬ C y → N x y → x = y)
    (markedLeaf : ∀ i, i ≠ 0 → ¬ C (mark i))
    (unique : ∀ x i j, i ≠ 0 → j ≠ 0 → N x (mark i) → N x (mark j) → i = j)
    (oldNoSmall : ∀ D : Finset V, D.card ≤ k → ¬ (∀ y, ∃ x ∈ D, N x y)) :
    ∃ f : V → Fin (k+1), ∀ D : Finset V, D.card ≤ k →
        ¬ (∀ y, ∃ x ∈ D, N x y ∨ f x = f y) := by
  classical
  let f : V → Fin (k+1) := fun x =>
    if h : ∃ i, i ≠ 0 ∧ N x (mark i) then Classical.choose h else 0
  have fi : ∀ x i, i ≠ 0 → (N x (mark i) ↔ f x = i) := by
    intro x i hi
    constructor
    · intro h
      have hex : ∃ j, j ≠ 0 ∧ N x (mark j) := ⟨i,hi,h⟩
      simp only [f, dif_pos hex]
      exact unique x _ i (Classical.choose_spec hex).1 hi (Classical.choose_spec hex).2 h
    · intro he
      by_cases hex : ∃ j, j ≠ 0 ∧ N x (mark j)
      · simp only [f,dif_pos hex] at he
        rw [← he]
        exact (Classical.choose_spec hex).2
      · simp only [f,dif_neg hex] at he
        exact False.elim (hi he.symm)
  have fl : ∀ i, i ≠ 0 → f (mark i) = i := fun i hi => (fi _ i hi).mp (refl _)
  have leafEq : ∀ x, ¬ C x → f x ≠ 0 → x = mark (f x) := by
    intro x hx hf
    exact indep x _ hx (markedLeaf _ hf) ((fi x _ hf).mpr rfl)
  have ln : ∀ x y, f x ≠ 0 → ¬ C y → f x = f y → N x y := by
    intro x y hx hy he
    have hyf : f y ≠ 0 := fun h => hx (he.trans h)
    rw [leafEq y hy hyf, ← he]
    exact (fi x _ hx).mpr rfl
  have nz : ∀ x y, ¬ C x → f x ≠ 0 → f y = 0 → ¬ N x y := by
    intro x y hx hf hy h
    have hh := symm x y h
    rw [leafEq x hx hf] at hh
    exact hf (((fi y (f x) hf).mp hh).symm.trans hy)
  have ez : ∃ v, f v = 0 := by
    by_contra hn
    push_neg at hn
    let S : Finset (Fin (k+1)) := Finset.univ.erase 0
    let D := S.image mark
    have hc : D.card ≤ k := by
      calc
        D.card ≤ S.card := Finset.card_image_le
        _ = k := by simp [S]
    apply oldNoSmall D hc
    intro y
    have hym : f y ∈ S := by simp [S,hn y]
    refine ⟨mark (f y), Finset.mem_image.mpr ⟨f y,hym,rfl⟩, ?_⟩
    exact symm _ _ ((fi y (f y) (hn y)).mpr rfl)
  exact ⟨f, fun D hD => preservation k N C f mark (fun i hi x => fi x i hi) fl clique ln nz ez oldNoSmall D hD⟩



theorem label_cover {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (k : ℕ) (N : V → V → Prop) (f : V → Fin (k+1)) :
    ∃ D : Finset V, D.card ≤ k+1 ∧ (∀ y, ∃ x ∈ D, N x y ∨ f x = f y) := by
  classical
  let rep : Fin (k+1) → V := fun i =>
    if h : ∃ x, f x = i then Classical.choose h else Classical.choice ‹Nonempty V›
  let D := (Finset.univ : Finset (Fin (k+1))).image rep
  refine ⟨D, ?_, ?_⟩
  · calc
      D.card ≤ (Finset.univ : Finset (Fin (k+1))).card := Finset.card_image_le
      _ = k+1 := by simp
  · intro y
    have hex : ∃ x, f x = f y := ⟨y,rfl⟩
    refine ⟨rep (f y), Finset.mem_image.mpr ⟨f y,Finset.mem_univ _,rfl⟩, Or.inr ?_⟩
    simp only [rep,dif_pos hex]
    exact Classical.choose_spec hex

#print axioms splitCriterion
#print axioms label_cover
end NearPacking
