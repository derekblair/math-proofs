import MathProofs.DyadicRank.SieveExact

/-! Bound the *final* signed answer. The field sieve needs no CRT radius
for an intermediate merged role or a partially accumulated subtraction. -/
noncomputable section
namespace DyadicRank.WordSieve
open Sieve Hier Sparse Finset
variable {V : Type} [Fintype V] [DecidableEq V]

def target (N : V → List V) (u v : Weight V) {p : ℕ} (w : Fin p → Weight V) : ℤ :=
  Sieve.visit (· - ·) p w (fun zs => masked false N (paths zs) u v)

theorem target_eq (o : Order V) (N : V → List V) (R M : ℕ)
    (u v : Weight V) {p : ℕ} (w : Fin p → Weight V) (hm : 1 ≤ M)
    (hu : small M u) (hv : small M v) (hw : ∀ i, small M (w i)) :
    target N u v w = labeled o N R M u v w := by
  apply Int.cast_injective (α := ℚ)
  rw [labeled_eq _ _ _ _ _ _ _ hm hu hv hw]
  unfold target inject
  apply visit_eq p M w hm hw
  intro zs _ _
  have he := count_cast ℚ false o N _ (build_ok N (depth o) o.vertices) R (paths zs) u v
  simpa only [Hier.run, paths, liftPath, List.map_map, Function.comp_def, List.map_cons,
    List.map_nil, build] using! he.symm

open scoped Classical in
theorem radius (o : Order V) (N : V → List V) (hn : ∀ x, x ∉ N x) (M : ℕ)
    (u v : Weight V) {p : ℕ} (w : Fin p → Weight V) (hm : 1 ≤ M)
    (hu : small M u) (hv : small M v) (hw : ∀ i, small M (w i)) :
    |target N u v w| ≤ ((Fintype.card V * M)^(2+p) : ℕ) := by
  rw [target_eq o N 1 M u v w hm hu hv hw,literal _ _ hn _ _ _ _ _ hm hu hv hw]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _x : V, ∑ _y : V, (M:ℤ)*M*(∑ _f : Fin p → V, (M:ℤ)^p) := by
      refine sum_le_sum fun x _ => (abs_sum_le_sum_abs _ _).trans ?_
      apply sum_le_sum
      intro y _
      split
      · rw [abs_mul,abs_mul]
        refine mul_le_mul (mul_le_mul (hu _) (hv _) (abs_nonneg _) (by positivity))
          ((abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)) (abs_nonneg _) (by positivity)
        intro f _
        split
        · rw [Finset.abs_prod]
          simpa only [prod_const,card_univ,Fintype.card_fin] using
            prod_le_prod₀ (s := (univ : Finset (Fin p))) (fun i _ => abs_nonneg (w i (f i)))
              (fun i _ => hw i (f i))
        · rw [abs_zero]; positivity
      · rw [abs_zero]; positivity
    _ = _ := by
      simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin,
        Nat.cast_pow,Nat.cast_mul,pow_add,mul_pow]
      ring

end DyadicRank.WordSieve
