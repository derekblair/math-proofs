import MathProofs.PolyspacePoset.PriceU

/-! Price A including the initial scan. The same upper bound works
on the dual because reversing the order preserves every antichain. -/
namespace PolyspacePoset.Volume
open Finset
variable {α : Type} [DecidableEq α] [PartialOrder α] [DecidableLT α]

omit [DecidableEq α] in
theorem dual_mass (P : Finset α) : zeta (α := αᵒᵈ) P = zeta P := by
  refine sum_congr rfl fun S _ => ?_
  unfold antWeight
  split <;> split
  · rfl
  · rename_i h k
    exact False.elim (k fun x hx y hy => h y hy x hx)
  · rename_i h k
    exact False.elim (h fun x hx y hy => k y hy x hx)
  · rfl

omit [DecidableEq α] in
theorem zeta_one (P : Finset α) : 1 ≤ zeta P := by
  have e : antWeight (∅ : Finset α) = 1 := by simp [antWeight]
  exact e.ge.trans (single_le_sum (fun S _ => antWeight_nonneg S)
    (mem_powerset.mpr (empty_subset P)))

theorem route_A {xs : List α} (hn : xs.Nodup) :
    (totalWork xs : ℚ) ≤ 5 * overhead xs.length *
      priceA xs.length (pairs (units xs)) (doubleLinks (groups xs)) (mixedLinks (groups xs))
        (pairs (bundles xs)) := by
  let P := xs.toFinset
  let n := xs.length
  have card : P.card = n := List.toFinset_card_of_nodup hn
  let p := priceA n (pairs (units xs)) (doubleLinks (groups xs)) (mixedLinks (groups xs))
    (pairs (bundles xs))
  have a : 2^n * zeta P ≤ p := ant_price hn
  have b : 2^n * zeta (α := αᵒᵈ) P ≤ p := (dual_mass P).symm ▸ a
  have l := priced_outer hn (d := P.card/2) (by change 2*(P.card/2) ≤ n+1; omega) a
  have r := (right_work xs P (P.card/2)).trans (priced_outer (α := αᵒᵈ) (xs := xs) hn
    (by change 2*(P.card-P.card/2) ≤ n+1; omega) b)
  have first : (2:ℚ)^n ≤ overhead n * p := by
    have ge := (le_mul_of_one_le_right (by positivity : (0:ℚ) ≤ 2^n) (zeta_one P)).trans a
    exact ge.trans (le_mul_of_one_le_left ((by positivity : (0:ℚ) ≤ 2^n).trans ge)
      (one_le_pow₀ (by simp)))
  let cost := fun I : Finset α => topWork xs I + topWork (α := αᵒᵈ) xs (P \ I)
  have eq : totalWork xs = 2^P.card + ∑ I ∈ ideals P (P.card/2), cost I := by
    unfold totalWork
    rw [hn.dedup]
    exact sweep_sum hn (Subset.refl P) (fun I s => s + cost I) id cost (fun _ _ _ => rfl) (2^P.card)
  rw [eq,Nat.cast_add,Nat.cast_sum,show (2^P.card:ℕ) = 2^n by rw [card]]
  simp only [cost,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,sum_add_distrib]
  apply le_trans (add_le_add first (add_le_add l r))
  change overhead n * p + (2*overhead n*p + 2*overhead n*p) ≤ 5*overhead n*p
  exact le_of_eq (by ring)

end PolyspacePoset.Volume
