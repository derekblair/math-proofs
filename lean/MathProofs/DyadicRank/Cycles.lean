import MathProofs.DyadicRank.Paths
import Mathlib.Data.Nat.Choose.Sum

/-! Independent exact reference for simple cycles by host-support inversion.
This enumerates host subsets. It does not give the packet's fast quotient algorithms. -/
noncomputable section
namespace DyadicRank
open Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem cancel_holes (s h : Finset V) (z : ℚ) :
    (∑ t ∈ s.powerset, (-1 : ℚ) ^ t.card * (if h ⊆ s \ t then z else 0)) =
      if h = s then z else 0 := by
  by_cases hs : h ⊆ s
  · have e : s.powerset.filter (fun t => h ⊆ s \ t) = (s \ h).powerset := by
      ext t
      rw [mem_filter, mem_powerset, mem_powerset]
      constructor
      · rintro ⟨ht, hh⟩ i hi
        exact mem_sdiff.mpr ⟨ht hi, fun ih => (mem_sdiff.mp (hh ih)).2 hi⟩
      · intro ht
        exact ⟨ht.trans sdiff_subset, fun i hi => mem_sdiff.mpr
          ⟨hs hi, fun ih => (mem_sdiff.mp (ht ih)).2 hi⟩⟩
    simp only [mul_ite, mul_zero, ← sum_filter, e, ← sum_mul]
    by_cases he : h = s
    · subst h
      simp
    · have hne : (s \ h).Nonempty :=
        sdiff_nonempty.mpr fun hh => he (Subset.antisymm hs hh)
      have hz : (∑ t ∈ (s \ h).powerset, (-1 : ℚ) ^ t.card) = 0 := by
        exact_mod_cast sum_powerset_neg_one_pow_card_of_nonempty hne
      rw [hz, zero_mul, ite_eq_right he]
  · rw [ite_eq_right (show h ≠ s from fun he => hs (le_of_eq he))]
    apply sum_eq_zero
    intro t _
    rw [ite_eq_right (fun hh => hs (hh.trans sdiff_subset)), mul_zero]

def fullSupport (k : ℕ) (F : Finset V → ℚ) : ℚ :=
  ∑ s ∈ powersetCard k (univ : Finset V), ∑ t ∈ s.powerset, (-1 : ℚ) ^ t.card * F (s \ t)

theorem fullSupport_eq {k : ℕ} (w : (Fin k → V) → ℚ) (F : Finset V → ℚ)
    (hF : ∀ s, F s = ∑ f, if univ.image f ⊆ s then w f else 0) :
    fullSupport k F = ∑ f, if Function.Injective f then w f else 0 := by
  unfold fullSupport
  simp_rw [hF, mul_sum, sum_comm (t := (univ : Finset (Fin k → V))) (s := Finset.powerset _),
    cancel_holes]
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  have he : (univ.image f).card = k ↔ Function.Injective f := by
    simpa using (card_image_iff (s := univ) (f := f))
  simp [sum_ite_eq, he]

/-- Restrict a walk by testing membership at each departure. -/
def restrictRows (A : Mat V) (s : Finset V) : Mat V :=
  Matrix.of fun x y => if x ∈ s then A x y else 0

omit [Fintype V] in
theorem restricted_walk (A : Mat V) (s : Finset V) (ws : List (V → ℚ))
    (x y : V) (f : Fin ws.length → V) :
    walk (restrictRows A s) ws x y f =
      if x ∈ s ∧ (∀ i, f i ∈ s) then walk A ws x y f else 0 := by
  induction ws generalizing x with
  | nil => simp [walk, restrictRows]
  | cons w ws ih =>
    simp only [walk, ih, List.length_cons, Fin.forall_fin_succ]
    simp only [restrictRows, Matrix.of_apply]
    by_cases hx : x ∈ s <;> by_cases hf : f 0 ∈ s <;>
      by_cases ht : ∀ i : Fin ws.length, f i.succ ∈ s <;> simp [hx, hf, ht]

def closed (A : Mat V) (ws : List (V → ℚ)) (u : V → ℚ)
    (f : Fin (ws.length + 1) → V) : ℚ :=
  u (f 0) * walk A ws (f 0) (f 0) (fun i => f i.succ)

def cycles (A : Mat V) (ws : List (V → ℚ)) (u : V → ℚ) : ℚ :=
  fullSupport (ws.length + 1) fun s =>
    ∑ x, u x * path (restrictRows A s) ws x x

/-- Labeled simple cycle sum of length ws.length+1. In particular the
lengths 4, 6, 7 and 8 use lists of lengths 3, 5, 6 and 7. -/
theorem cycles_literal (A : Mat V) (ws : List (V → ℚ)) (u : V → ℚ) :
    cycles A ws u = ∑ f, if Function.Injective f then closed A ws u f else 0 := by
  apply fullSupport_eq
  intro s
  rw [sum_tuples]
  apply sum_congr rfl
  intro x _
  rw [path_literal, mul_sum]
  apply sum_congr rfl
  intro f _
  have he : univ.image (Fin.cons x f : Fin (ws.length+1) → V) ⊆ s ↔
      x ∈ s ∧ ∀ i, f i ∈ s := by
    simp [image_subset_iff, Fin.forall_fin_succ]
  simp only [he, restricted_walk, mul_ite, mul_zero, closed, Fin.cons_zero, Fin.cons_succ]

end DyadicRank
