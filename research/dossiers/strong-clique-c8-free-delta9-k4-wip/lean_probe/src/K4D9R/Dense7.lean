module

public import K4D9R.Dense

/-!
K4D9R.Dense7 — 7-vertex dense facts by deleting a minimum-degree vertex (native, Neon review pending): for symmetric
irreflexive `r` on `Fin 7` with `cntL 7 r = 2e` even, e ≥ 15 ⇒ K3 and e ≥ 17 ⇒ K5 − e (via K4D9R.Dense on 6 vertices).
-/

@[expose] public section
namespace K4D9R.Dense
open Finset

def dg {n : ℕ} (r : Fin n → Fin n → Bool) (v : Fin n) : ℕ := ∑ j, if r v j then 1 else 0

theorem cntL_eq {n : ℕ} (r : Fin n → Fin n → Bool) : cntL n r = ∑ i, dg r i := by
  unfold cntL dg; rw [← Fin.sum_univ_def]; exact Finset.sum_congr rfl fun i _ => by rw [← Fin.sum_univ_def]

theorem cntL_del {n : ℕ} (r : Fin (n + 1) → Fin (n + 1) → Bool) (hs : ∀ i j, r i j = r j i) (hi : ∀ i, r i i = false)
    (v : Fin (n + 1)) : cntL (n + 1) r = 2 * dg r v + cntL n (fun i j => r (v.succAbove i) (v.succAbove j)) := by
  rw [cntL_eq, cntL_eq, Fin.sum_univ_succAbove _ v]
  have h1 : ∀ i : Fin n, dg r (v.succAbove i) = (if r v (v.succAbove i) then 1 else 0) +
      dg (fun i j => r (v.succAbove i) (v.succAbove j)) i := by
    intro i; unfold dg; rw [Fin.sum_univ_succAbove _ v, hs]
  have h2 : dg r v = ∑ i : Fin n, if r v (v.succAbove i) then 1 else 0 := by
    unfold dg; rw [Fin.sum_univ_succAbove _ v, hi]; simp
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, ← h2]
  omega

theorem exists_low {n : ℕ} (r : Fin (n + 1) → Fin (n + 1) → Bool) :
    ∃ v, (n + 1) * dg r v ≤ cntL (n + 1) r := by
  obtain ⟨v, -, hv⟩ := Finset.exists_min_image Finset.univ (dg r) Finset.univ_nonempty
  refine ⟨v, ?_⟩
  rw [cntL_eq]
  have := Finset.card_nsmul_le_sum Finset.univ (dg r) (dg r v) fun i _ => hv i (Finset.mem_univ _)
  simpa using this

theorem del6 (r : Fin 7 → Fin 7 → Bool) (hs : ∀ i j, r i j = r j i) (hi : ∀ i, r i i = false) :
    ∃ v : Fin 7, 7 * dg r v ≤ cntL 7 r ∧ cntL 7 r = 2 * dg r v + cntL 6 (fun i j => r (v.succAbove i) (v.succAbove j)) := by
  obtain ⟨v, hv⟩ := exists_low r
  exact ⟨v, hv, cntL_del r hs hi v⟩

theorem tri7 (r : Fin 7 → Fin 7 → Bool) (hs : ∀ i j, r i j = r j i) (hi : ∀ i, r i i = false) (h : 30 ≤ cntL 7 r) :
    ∃ i j k, r i j = true ∧ r i k = true ∧ r j k = true := by
  obtain ⟨v, h1, h2⟩ := del6 r hs hi
  obtain ⟨i, j, k, a, b, c⟩ := tri6 (fun i j => r (v.succAbove i) (v.succAbove j)) (fun i j => hs _ _) (fun i => hi _)
    (by omega)
  exact ⟨_, _, _, a, b, c⟩

theorem k5m7 (r : Fin 7 → Fin 7 → Bool) (hs : ∀ i j, r i j = r j i) (hi : ∀ i, r i i = false) (h : 34 ≤ cntL 7 r)
    (hev : cntL 7 r % 2 = 0) :
    ∃ a0 a1 a2 a3 a4, r a0 a1 = true ∧ r a0 a2 = true ∧ r a0 a3 = true ∧ r a0 a4 = true ∧ r a1 a2 = true ∧
      r a1 a3 = true ∧ r a1 a4 = true ∧ r a2 a3 = true ∧ r a2 a4 = true ∧ a3 ≠ a4 := by
  obtain ⟨v, h1, h2⟩ := del6 r hs hi
  obtain ⟨a0, a1, a2, a3, a4, c01, c02, c03, c04, c12, c13, c14, c23, c24, h34⟩ :=
    k5m6 (fun i j => r (v.succAbove i) (v.succAbove j)) (fun i j => hs _ _) (fun i => hi _) (by omega)
  exact ⟨_, _, _, _, _, c01, c02, c03, c04, c12, c13, c14, c23, c24, fun e => h34 (Fin.succAbove_right_injective e)⟩

end K4D9R.Dense
end
