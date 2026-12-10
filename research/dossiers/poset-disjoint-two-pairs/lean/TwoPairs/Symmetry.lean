import TwoPairs.Model
import Mathlib.Data.Fin.VecNotation

/-!
# Symmetries of the gap model

Three bijections between gap models, each transporting the counts `num`:

* `swapE`: exchanging the names of the chains `B = {b₁ < b₂}` and `C = {c₁ < c₂}`;
* `dualE n`: the dual (order-reversed) poset, for a chain of length `n ≥ u_q` (Lemma 3.3 of the
  paper): `b₁ ↔ b₂`, `c₁ ↔ c₂`, every gap `g ↦ n - g`, profile `(l, u) ↦ (n - u, n - l)`;
* `shiftE k`: deleting the `k` chain elements below all of `Q` (ordinal-sum normalization,
  Lemma 4.1): every gap and endpoint `↦ · - k`.

Balanced pairs transfer back along `swapE` and `shiftE` (`hasBal_of_swap`, `hasBal_of_shift`).
-/

namespace TwoPairs

open Finset

@[simp] theorem v4_0 {α : Type*} (a b c d : α) : ![a, b, c, d] 0 = a := rfl
@[simp] theorem v4_1 {α : Type*} (a b c d : α) : ![a, b, c, d] 1 = b := rfl
@[simp] theorem v4_2 {α : Type*} (a b c d : α) : ![a, b, c, d] 2 = c := rfl
@[simp] theorem v4_3 {α : Type*} (a b c d : α) : ![a, b, c, d] 3 = d := rfl

theorem fin4_funext {f g : Fin 4 → ℕ} (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2)
    (h3 : f 3 = g 3) : f = g := by
  funext i; fin_cases i <;> assumption

/-- The six interleavings, each with its chain of gap inequalities. -/
theorem valid_iff (κ K : ℕ) (g : Fin 4 → ℕ) : Valid κ K g ↔
    (κ = 0 ∧ K = 0 ∧ g 0 ≤ g 1 ∧ g 1 ≤ g 2 ∧ g 2 ≤ g 3) ∨
    (κ = 0 ∧ K = 1 ∧ g 0 ≤ g 2 ∧ g 2 ≤ g 1 ∧ g 1 ≤ g 3) ∨
    (κ = 0 ∧ K = 2 ∧ g 0 ≤ g 2 ∧ g 2 ≤ g 3 ∧ g 3 ≤ g 1) ∨
    (κ = 1 ∧ K = 1 ∧ g 2 ≤ g 0 ∧ g 0 ≤ g 1 ∧ g 1 ≤ g 3) ∨
    (κ = 1 ∧ K = 2 ∧ g 2 ≤ g 0 ∧ g 0 ≤ g 3 ∧ g 3 ≤ g 1) ∨
    (κ = 2 ∧ K = 2 ∧ g 2 ≤ g 3 ∧ g 3 ≤ g 0 ∧ g 0 ≤ g 1) := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    rcases (by omega : (κ = 0 ∧ K = 0) ∨ (κ = 0 ∧ K = 1) ∨ (κ = 0 ∧ K = 2) ∨ (κ = 1 ∧ K = 1) ∨
        (κ = 1 ∧ K = 2) ∨ (κ = 2 ∧ K = 2)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl, by omega, by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl, by omega, by omega, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by omega, by omega, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by omega, by omega, by omega⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by omega, by omega, by omega⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by omega, by omega, by omega⟩))))
  · rintro (⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ |
      ⟨rfl, rfl, h⟩) <;> unfold Valid <;> omega

/-- The six interleavings (as a list, for `decide`). -/
def S6' : List (ℕ × ℕ) := [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]

/-- A property of the interleaving `(κ, K)` of a valid extension, checked on the six cases. -/
theorem forall_valid {κ K : ℕ} {g : Fin 4 → ℕ} (P : ℕ → ℕ → Prop) (hv : Valid κ K g)
    (h00 : P 0 0) (h01 : P 0 1) (h02 : P 0 2) (h11 : P 1 1) (h12 : P 1 2) (h22 : P 2 2) :
    P κ K := by
  rcases (valid_iff κ K g).1 hv with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ |
    ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> assumption

/-- Counts are transported by a bijection `φ : X l u → X l' u'` with inverse `ψ`. -/
theorem num_transfer {l u l' u' : Fin 4 → ℕ} (φ ψ : Ext → Ext)
    (hφ : ∀ x ∈ X l u, φ x ∈ X l' u') (hψ : ∀ y ∈ X l' u', ψ y ∈ X l u)
    (hψφ : ∀ x ∈ X l u, ψ (φ x) = x) (hφψ : ∀ y ∈ X l' u', φ (ψ y) = y)
    (p : Ext → Prop) [DecidablePred p] :
    num l' u' p = num l u (fun x => p (φ x)) := by
  unfold num
  refine card_nbij' ψ φ ?_ ?_ ?_ ?_
  · intro y hy
    rw [mem_coe, mem_filter] at hy ⊢
    exact ⟨hψ y hy.1, by rw [hφψ y hy.1]; exact hy.2⟩
  · intro x hx
    rw [mem_coe, mem_filter] at hx ⊢
    exact ⟨hφ x hx.1, hx.2⟩
  · intro y hy
    rw [mem_coe, mem_filter] at hy
    exact hφψ y hy.1
  · intro x hx
    rw [mem_coe, mem_filter] at hx
    exact hψφ x hx.1

theorem ext_eq_num_true (l u : Fin 4 → ℕ) : ext l u = num l u (fun _ => True) :=
  (num_true l u).symm

/-! ### Exchanging `B` and `C` -/

/-- `(v_{b₁}, v_{b₂}, v_{c₁}, v_{c₂}) ↦ (v_{c₁}, v_{c₂}, v_{b₁}, v_{b₂})`. -/
def swapV (v : Fin 4 → ℕ) : Fin 4 → ℕ := ![v 2, v 3, v 0, v 1]

/-- Exchange of `B` and `C`: the new `κ` is the number of `b`'s before `c₁`, the new `K` the
number of `b`'s before `c₂`. -/
def swapE (x : Ext) : Ext :=
  ((if x.1 = 0 then 1 else 0) + (if x.2.1 = 0 then 1 else 0),
    (if x.1 ≤ 1 then 1 else 0) + (if x.2.1 ≤ 1 then 1 else 0), swapV x.2.2)

theorem swapE_mem {l u : Fin 4 → ℕ} {x : Ext} (hx : x ∈ X l u) :
    swapE x ∈ X (swapV l) (swapV u) := by
  obtain ⟨κ, K, g⟩ := x
  rw [mem_X'] at hx
  simp only [swapE, swapV]
  rw [mem_X', valid_iff] at *
  simp only [v4_0, v4_1, v4_2, v4_3]
  obtain ⟨hb0, hb1, hb2, hb3, hv⟩ := hx
  refine ⟨hb2, hb3, hb0, hb1, ?_⟩
  rcases hv with ⟨rfl, rfl, hv⟩ | ⟨rfl, rfl, hv⟩ | ⟨rfl, rfl, hv⟩ | ⟨rfl, rfl, hv⟩ |
    ⟨rfl, rfl, hv⟩ | ⟨rfl, rfl, hv⟩ <;> simp <;> omega

theorem swapE_swapE {l u : Fin 4 → ℕ} {x : Ext} (hx : x ∈ X l u) : swapE (swapE x) = x := by
  obtain ⟨κ, K, g⟩ := x
  have hv := (mem_X'.1 hx).2.2.2.2
  simp only [swapE, swapV, v4_0, v4_1, v4_2, v4_3]
  refine Prod.ext ?_ (Prod.ext ?_ (fin4_funext rfl rfl rfl rfl))
  · exact forall_valid (fun κ K => ((if (if κ = 0 then 1 else 0) + (if K = 0 then 1 else 0) = 0
      then 1 else 0) + if (if κ ≤ 1 then 1 else 0) + (if K ≤ 1 then 1 else 0) = 0 then 1 else 0)
      = κ) hv (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  · exact forall_valid (fun κ K => ((if (if κ = 0 then 1 else 0) + (if K = 0 then 1 else 0) ≤ 1
      then 1 else 0) + if (if κ ≤ 1 then 1 else 0) + (if K ≤ 1 then 1 else 0) ≤ 1 then 1 else 0)
      = K) hv (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)

theorem swapV_swapV (v : Fin 4 → ℕ) : swapV (swapV v) = v :=
  fin4_funext rfl rfl rfl rfl

theorem num_swap (l u : Fin 4 → ℕ) (p : Ext → Prop) [DecidablePred p] :
    num (swapV l) (swapV u) p = num l u (fun x => p (swapE x)) := by
  refine num_transfer swapE swapE (fun x hx => swapE_mem hx) (fun y hy => ?_)
    (fun x hx => swapE_swapE hx) (fun y hy => swapE_swapE hy) p
  have := swapE_mem hy
  rwa [swapV_swapV, swapV_swapV] at this

theorem ext_swap (l u : Fin 4 → ℕ) : ext (swapV l) (swapV u) = ext l u := by
  rw [ext_eq_num_true, num_swap, ← ext_eq_num_true]

/-! ### Order duality -/

/-- `(v_{b₁}, v_{b₂}, v_{c₁}, v_{c₂}) ↦ (n - v_{b₂}, n - v_{b₁}, n - v_{c₂}, n - v_{c₁})`. -/
def dualV (n : ℕ) (v : Fin 4 → ℕ) : Fin 4 → ℕ := ![n - v 1, n - v 0, n - v 3, n - v 2]

/-- The extension of the dual poset with the reversed linear order. -/
def dualE (n : ℕ) (x : Ext) : Ext := (2 - x.2.1, 2 - x.1, dualV n x.2.2)

theorem dualE_mem {n : ℕ} {l u : Fin 4 → ℕ} (hn : ∀ i, u i ≤ n) {x : Ext} (hx : x ∈ X l u) :
    dualE n x ∈ X (dualV n u) (dualV n l) := by
  obtain ⟨κ, K, g⟩ := x
  rw [mem_X'] at hx
  have h0 := hn 0; have h1 := hn 1; have h2 := hn 2; have h3 := hn 3
  simp only [dualE, dualV]
  rw [mem_X']
  unfold Valid at hx ⊢
  simp only [v4_0, v4_1, v4_2, v4_3]
  omega

theorem dualE_dualE {n : ℕ} {l u : Fin 4 → ℕ} (hn : ∀ i, u i ≤ n) {x : Ext} (hx : x ∈ X l u) :
    dualE n (dualE n x) = x := by
  obtain ⟨κ, K, g⟩ := x
  rw [mem_X'] at hx
  unfold Valid at hx
  have h0 := hn 0; have h1 := hn 1; have h2 := hn 2; have h3 := hn 3
  simp only [dualE, dualV, v4_0, v4_1, v4_2, v4_3]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp only; omega
  · dsimp only; omega
  · exact fin4_funext (by simp only [v4_0]; omega) (by simp only [v4_1]; omega)
      (by simp only [v4_2]; omega) (by simp only [v4_3]; omega)

theorem dualV_dualV {n : ℕ} {v : Fin 4 → ℕ} (hv : ∀ i, v i ≤ n) : dualV n (dualV n v) = v := by
  have h0 := hv 0; have h1 := hv 1; have h2 := hv 2; have h3 := hv 3
  exact fin4_funext (by simp only [dualV, v4_0, v4_1]; omega)
    (by simp only [dualV, v4_0, v4_1]; omega) (by simp only [dualV, v4_2, v4_3]; omega)
    (by simp only [dualV, v4_2, v4_3]; omega)

theorem dualV_le (n : ℕ) (v : Fin 4 → ℕ) (i : Fin 4) : dualV n v i ≤ n := by
  fin_cases i <;> simp only [dualV, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, v4_0, v4_1, v4_2,
    v4_3] <;> omega

theorem num_dual {n : ℕ} {l u : Fin 4 → ℕ} (hl : ∀ i, l i ≤ n) (hu : ∀ i, u i ≤ n)
    (p : Ext → Prop) [DecidablePred p] :
    num (dualV n u) (dualV n l) p = num l u (fun x => p (dualE n x)) := by
  refine num_transfer (dualE n) (dualE n) (fun x hx => dualE_mem hu hx) (fun y hy => ?_)
    (fun x hx => dualE_dualE hu hx) (fun y hy => dualE_dualE (dualV_le n l) hy) p
  have := dualE_mem (dualV_le n l) hy
  rwa [dualV_dualV hl, dualV_dualV hu] at this

theorem ext_dual {n : ℕ} {l u : Fin 4 → ℕ} (hl : ∀ i, l i ≤ n) (hu : ∀ i, u i ≤ n) :
    ext (dualV n u) (dualV n l) = ext l u := by
  rw [ext_eq_num_true, num_dual hl hu, ← ext_eq_num_true]

/-! ### Shifting the chain -/

/-- Lower every endpoint by `k`. -/
def shiftV (k : ℕ) (v : Fin 4 → ℕ) : Fin 4 → ℕ := fun i => v i - k

/-- Delete the `k` chain elements below all of `Q`. -/
def shiftE (k : ℕ) (x : Ext) : Ext := (x.1, x.2.1, fun i => x.2.2 i - k)

/-- Re-insert `k` chain elements below all of `Q`. -/
def unshiftE (k : ℕ) (x : Ext) : Ext := (x.1, x.2.1, fun i => x.2.2 i + k)

theorem num_shift {k : ℕ} {l u : Fin 4 → ℕ} (hk : ∀ i, k ≤ l i) (hku : ∀ i, k ≤ u i)
    (p : Ext → Prop) [DecidablePred p] :
    num (shiftV k l) (shiftV k u) p = num l u (fun x => p (shiftE k x)) := by
  have k0 := hk 0; have k1 := hk 1; have k2 := hk 2; have k3 := hk 3
  have k0' := hku 0; have k1' := hku 1; have k2' := hku 2; have k3' := hku 3
  refine num_transfer (shiftE k) (unshiftE k) ?_ ?_ ?_ ?_ p
  · rintro ⟨κ, K, g⟩ hx
    rw [mem_X'] at hx
    simp only [shiftE]
    rw [mem_X']
    unfold Valid at hx ⊢
    simp only [shiftV]
    omega
  · rintro ⟨κ, K, g⟩ hx
    rw [mem_X'] at hx
    simp only [unshiftE]
    rw [mem_X']
    unfold Valid at hx ⊢
    simp only [shiftV] at hx ⊢
    omega
  · rintro ⟨κ, K, g⟩ hx
    rw [mem_X'] at hx
    simp only [shiftE, unshiftE]
    refine Prod.ext rfl (Prod.ext rfl (fin4_funext ?_ ?_ ?_ ?_)) <;> dsimp only <;> omega
  · rintro ⟨κ, K, g⟩ hx
    simp only [shiftE, unshiftE]
    refine Prod.ext rfl (Prod.ext rfl (fin4_funext ?_ ?_ ?_ ?_)) <;> simp

theorem ext_shift {k : ℕ} {l u : Fin 4 → ℕ} (hk : ∀ i, k ≤ l i) (hku : ∀ i, k ≤ u i) :
    ext (shiftV k l) (shiftV k u) = ext l u := by
  rw [ext_eq_num_true, num_shift hk hku, ← ext_eq_num_true]

/-! ### Transfer of balanced pairs -/

theorem hasBal_of_swap {l u : Fin 4 → ℕ} (hb : HasBal (swapV l) (swapV u)) : HasBal l u := by
  -- each cross event of the exchanged poset is the complement of a cross event of `P`
  have cross : ∀ (p q : ℕ → ℕ → Prop) [∀ a b, Decidable (p a b)] [∀ a b, Decidable (q a b)],
      (∀ s ∈ S6', (p (swapE (s.1, s.2, fun _ => 0)).1 (swapE (s.1, s.2, fun _ => 0)).2.1 ↔
        ¬ q s.1 s.2)) →
      Bal (ext (swapV l) (swapV u)) (num (swapV l) (swapV u) fun x => p x.1 x.2.1) →
      Bal (ext l u) (num l u fun x => q x.1 x.2.1) := by
    intro p q _ _ h hb
    rw [ext_swap, num_swap, num_congr l u (q := fun x => ¬ q x.1 x.2.1) ?_, bal_num_not] at hb
    · exact hb
    rintro ⟨κ, K, g⟩ hx
    have hv := (mem_X'.1 hx).2.2.2.2
    exact forall_valid (fun κ K => p (swapE (κ, K, g)).1 (swapE (κ, K, g)).2.1 ↔ ¬ q κ K) hv
      (h (0, 0) (by decide)) (h (0, 1) (by decide)) (h (0, 2) (by decide))
      (h (1, 1) (by decide)) (h (1, 2) (by decide)) (h (2, 2) (by decide))
  rcases hb with hb | hb | hb | hb | ⟨q, j, h1, h2, hb⟩
  · -- new `b₁ ≺ c₁` is old `c₁ ≺ b₁`
    exact Or.inl (cross (fun a _ => a = 0) (fun a _ => a = 0) (by decide) hb)
  · -- new `b₁ ≺ c₂` is old `c₁ ≺ b₂`
    exact Or.inr (Or.inr (Or.inl (cross (fun a _ => a ≤ 1) (fun _ b => b = 0) (by decide) hb)))
  · -- new `b₂ ≺ c₁` is old `c₂ ≺ b₁`
    exact Or.inr (Or.inl (cross (fun _ b => b = 0) (fun a _ => a ≤ 1) (by decide) hb))
  · -- new `b₂ ≺ c₂` is old `c₂ ≺ b₂`
    exact Or.inr (Or.inr (Or.inr (Or.inl (cross (fun _ b => b ≤ 1) (fun _ b => b ≤ 1)
      (by decide) hb))))
  · -- chain pairs: the gap of the new `q` is the gap of the old `σ q`
    rw [ext_swap, num_swap] at hb
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨![2, 3, 0, 1] q, j, ?_, ?_, ?_⟩)))
    · fin_cases q <;> exact h1
    · fin_cases q <;> exact h2
    · convert hb using 2
      fin_cases q <;> rfl

theorem hasBal_of_shift {k : ℕ} {l u : Fin 4 → ℕ} (hk : ∀ i, k ≤ l i) (hku : ∀ i, k ≤ u i)
    (hb : HasBal (shiftV k l) (shiftV k u)) : HasBal l u := by
  rw [HasBal, ext_shift hk hku, num_shift hk hku, num_shift hk hku, num_shift hk hku,
    num_shift hk hku] at hb
  rcases hb with hb | hb | hb | hb | ⟨q, j, h1, h2, hb⟩
  · exact Or.inl hb
  · exact Or.inr (Or.inl hb)
  · exact Or.inr (Or.inr (Or.inl hb))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hb)))
  · rw [num_shift hk hku] at hb
    simp only [shiftV] at h1 h2
    have hkq := hk q
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨q, j + k, by omega, by omega, ?_⟩)))
    rwa [num_congr l u (q := fun x => x.2.2 q ≤ j + k) fun ⟨κ, K, g⟩ hx => by
      have := ((mem_X.1 hx).1 q).1
      simp only [shiftE]
      omega] at hb

end TwoPairs
