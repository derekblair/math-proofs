import MathProofs.PosetSharedMiddle.ACPP.Positions
import MathProofs.PosetSharedMiddle.ACPP.LinExtList
import MathProofs.PosetSharedMiddle.ACPP.Defs

/-!
# [BFT95, Theorem 3.2]: `L(1,1) L(2,2) ≤ L(1,2) L(2,1)`

`bftCrossProduct : BFTCrossProduct`: for `x, y, z` in a finite poset,
`p(1,1) p(2,2) ≤ p(1,2) p(2,1)`, where `p(i, j) = P[f(y) - f(x) = i, f(z) - f(y) = j]`.

The proof is [BFT95]'s. Split a linear extension at `y`. The elements before `y` form a set
`S ∌ y` that is closed downward and contains every element below `y` (`splits`); the linear
extension is a linear extension of `S`, then `y`, then a linear extension of the up-set
`T(S) = X \ (S ∪ {y})` (`card_filter_listExts_split`). Hence (`card_bftEvent_eq`)
`L(i, j) = ∑_S g_i(S) f_j(T(S))`, where `g_i(S)` counts the linear extensions of `S` with
exactly `i - 1` elements after `x` (`rposCount S x (i - 1)`), and `f_j(T)` those of `T` with
`z` in position `j` (`posCount T z (j - 1)`). The splits are closed under `∩` and `∪`, and `T`
exchanges them. The inequality (**) for `f` (`posCount_cross`) and for `g` (`rposCount_cross`)
give `α(S) β(S') ≤ γ(S ∩ S') δ(S ∪ S')` for `α = g₁f₁`, `β = g₂f₂`, `γ = g₁f₂`, `δ = g₂f₁`, and
the four functions theorem gives `L(1,1) L(2,2) ≤ L(1,2) L(2,1)` (`crossCount_mul_le`).

[BFT95] first "suppose that `x < y < z` in `P`, since we are counting only linear extensions
where these relations are satisfied", and that `y` is the only element between `x` and `z`,
"since otherwise `L(1, 1) = 0`". The decomposition above needs neither: `g_i(S) = 0` unless
`x ∈ S`, and `f_j(T) = 0` unless `z ∈ T`. So `crossCount_mul_le` holds for all `x, y, z`.
-/

namespace PosetSharedMiddle

open Finset
open scoped FinsetFamily

section Theorem32

variable {β : Type} [PartialOrder β] [Fintype β] [DecidableEq β] [DecidableLT β]

/-- `∑_S g_{i+1}(S) f_{j+1}(T(S))`: the linear extensions with `x` exactly `i + 1` places before
`y` and `z` exactly `j + 1` places after, counted through the split at `y`. -/
noncomputable def crossCount (x y z : β) (i j : ℕ) : ℕ :=
  ∑ S ∈ splits (univ : Finset β) y, rposCount S x i * posCount ((univ \ S).erase y) z j

/-- **The decomposition of [BFT95, proof of Theorem 3.2]**: `L(i + 1, j + 1) = ∑_S g f`. -/
theorem card_bftEvent_eq (x y z : β) (i j : ℕ) :
    Nat.card {L : LinExt β //
        ((L.1 y : ℕ) : ℤ) - (L.1 x : ℕ) = i + 1 ∧ ((L.1 z : ℕ) : ℤ) - (L.1 y : ℕ) = j + 1} =
      crossCount x y z i j := by
  have hE : ∀ L : LinExt β,
      (((L.1 y : ℕ) : ℤ) - (L.1 x : ℕ) = i + 1 ∧ ((L.1 z : ℕ) : ℤ) - (L.1 y : ℕ) = j + 1) ↔
        ((L.toList.take (L.toList.idxOf y)).reverse[i]? = some x ∧
          (L.toList.drop (L.toList.idxOf y + 1))[j]? = some z) := by
    intro L
    rw [LinExt.idxOf_toList, LinExt.reverse_take_getElem? L (L.1 y).isLt.le,
      LinExt.drop_getElem?]
    omega
  rw [Nat.card_congr (Equiv.subtypeEquivRight hE),
    natCard_linExt_eq fun l => (l.take (l.idxOf y)).reverse[i]? = some x ∧
      (l.drop (l.idxOf y + 1))[j]? = some z,
    card_filter_listExts_split (mem_univ y) fun l₁ l₂ => l₁.reverse[i]? = some x ∧
      l₂[j]? = some z]
  refine sum_congr rfl fun S _ => ?_
  rw [filter_product (fun l₁ : List β => l₁.reverse[i]? = some x)
    fun l₂ : List β => l₂[j]? = some z, card_product]
  rfl

/-- The complement of a split, `T(S) = X \ (S ∪ {y})`, is an up-set. -/
theorem upClosed_of_mem_splits {y : β} {S : Finset β} (hS : S ∈ splits (univ : Finset β) y) :
    ∀ a ∈ (univ \ S).erase y, ∀ b, a < b → b ∈ (univ \ S).erase y := by
  obtain ⟨-, hdown, hbelow⟩ := mem_splits.1 hS
  intro a ha b hab
  simp only [mem_erase, mem_sdiff, mem_univ, true_and] at ha ⊢
  refine ⟨fun hby => ha.2 (hbelow a (mem_univ a) (hby ▸ hab)), fun hbS => ?_⟩
  exact ha.2 (hdown b hbS a (mem_univ a) hab)

/-- **[BFT95, Theorem 3.2]** in counts: `L(1,1) L(2,2) ≤ L(1,2) L(2,1)`. -/
theorem crossCount_mul_le (x y z : β) :
    crossCount x y z 0 0 * crossCount x y z 1 1 ≤ crossCount x y z 0 1 * crossCount x y z 1 0 := by
  set 𝒮 := splits (univ : Finset β) y
  let F : ℕ → ℕ → Finset β → ℕ := fun i j S =>
    if S ∈ 𝒮 then rposCount S x i * posCount ((univ \ S).erase y) z j else 0
  have hsum : ∀ i j, crossCount x y z i j = ∑ S ∈ 𝒮, F i j S :=
    fun i j => sum_congr rfl fun S hS => (ite_eq_left hS).symm
  have hT : ∀ S S' : Finset β, (univ \ S).erase y ∪ (univ \ S').erase y =
      (univ \ (S ∩ S')).erase y := fun S S' => by
    ext a
    simp only [mem_union, mem_erase, mem_sdiff, mem_univ, true_and, mem_inter]
    tauto
  have hT' : ∀ S S' : Finset β, (univ \ S).erase y ∩ (univ \ S').erase y =
      (univ \ (S ∪ S')).erase y := fun S S' => by
    ext a
    simp only [mem_inter, mem_erase, mem_sdiff, mem_univ, true_and, mem_union]
    tauto
  have h4 := four_functions_theorem (F 0 0) (F 1 1) (F 0 1) (F 1 0) (fun _ => Nat.zero_le _)
    (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _) ?_ 𝒮 𝒮
  · rw [hsum, hsum, hsum, hsum]
    refine h4.trans (Nat.mul_le_mul (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Nat.zero_le _)
      (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Nat.zero_le _))
    · intro S hS
      obtain ⟨A, hA, B, hB, rfl⟩ := mem_infs.1 hS
      exact inter_mem_splits hA hB
    · intro S hS
      obtain ⟨A, hA, B, hB, rfl⟩ := mem_sups.1 hS
      exact union_mem_splits hA hB
  · intro S S'
    by_cases hS : S ∈ 𝒮
    swap
    · simp [F, hS]
    by_cases hS' : S' ∈ 𝒮
    swap
    · simp [F, hS']
    have hI : S ∩ S' ∈ 𝒮 := inter_mem_splits hS hS'
    have hU : S ∪ S' ∈ 𝒮 := union_mem_splits hS hS'
    simp only [F, inf_eq_inter, sup_eq_union, ite_eq_left hS, ite_eq_left hS', ite_eq_left hI,
      ite_eq_left hU]
    have hg := rposCount_cross (S := S) (S' := S')
      (fun a ha b hba => (mem_splits.1 hS).2.1 a ha b (mem_univ b) hba)
      (fun a ha b hba => (mem_splits.1 hS').2.1 a ha b (mem_univ b) hba) x
    have hf := posCount_cross (upClosed_of_mem_splits hS) (upClosed_of_mem_splits hS') z
    rw [hT, hT'] at hf
    calc rposCount S x 0 * posCount ((univ \ S).erase y) z 0 *
          (rposCount S' x 1 * posCount ((univ \ S').erase y) z 1)
        = (rposCount S x 0 * rposCount S' x 1) *
            (posCount ((univ \ S).erase y) z 0 * posCount ((univ \ S').erase y) z 1) := by ring
      _ ≤ (rposCount (S ∪ S') x 1 * rposCount (S ∩ S') x 0) *
            (posCount ((univ \ (S ∩ S')).erase y) z 1 *
              posCount ((univ \ (S ∪ S')).erase y) z 0) := Nat.mul_le_mul hg hf
      _ = rposCount (S ∩ S') x 0 * posCount ((univ \ (S ∩ S')).erase y) z 1 *
            (rposCount (S ∪ S') x 1 * posCount ((univ \ (S ∪ S')).erase y) z 0) := by ring

end Theorem32

/-- **[BFT95, Theorem 3.2]**: "For any finite poset `P`, `L(1,1) L(2,2) ≤ L(1,2) L(2,1)`, and
therefore `p(1,1) p(2,2) ≤ p(1,2) p(2,1)`." -/
theorem bftCrossProduct : BFTCrossProduct := by
  intro β _ _ x y z _ _ _
  classical
  have hp : ∀ (i j : ℕ) (a b : ℤ), a = i + 1 → b = j + 1 →
      bftP x y z a b = (crossCount x y z i j : ℝ) / Nat.card (LinExt β) := by
    rintro i j a b rfl rfl
    rw [bftP, prob, card_bftEvent_eq]
  rw [hp 0 0 1 1 (by norm_num) (by norm_num), hp 1 1 2 2 (by norm_num) (by norm_num),
    hp 0 1 1 2 (by norm_num) (by norm_num), hp 1 0 2 1 (by norm_num) (by norm_num),
    div_mul_div_comm, div_mul_div_comm]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast crossCount_mul_le x y z

end PosetSharedMiddle
