import MathProofs.PooledExposure.Determinant
import MathProofs.PooledExposure.Hermite
import Mathlib.FieldTheory.Minpoly.Field

/-!
# Full rank for every capped square selection
-/

noncomputable section
namespace PooledExposure
open Matrix Polynomial Finset
open scoped Classical

variable {J E F : Type} [Fintype J] [Field E] [Field F]
  {e k : J → ℕ} {b : ℕ}

def system (τ : Row e ≃ Fin b) (β : J → E) (z : Row e → E) : Rows e E where
  a i d := z i ^ (d + 1)
  H j d l := (taylor (β j) (X ^ (τ l).val)).coeff d

lemma action (τ : Row e ≃ Fin b) (β : J → E) (z : Row e → E)
    (φ : E →+* F) (w : ∀ i : Row e, Fin (k i.1) → F)
    (v : Fin b → F) (i : Row e) :
    ((system τ β z).combine k φ w *ᵥ (v ∘ τ)) i =
      ∑ d : Fin (k i.1), w i d * φ (z i) ^ (d.val+1) * jet (φ (β i.1)) v d.val := by
  simp only [mulVec, dotProduct, Rows.combine, system, of_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Function.comp_apply, sum_mul, map_pow]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [jet_sum, mul_sum]
  apply Fintype.sum_equiv τ
  intro l
  rw [← coeff_map, map_taylor, Polynomial.map_pow, map_X, mul_assoc]

private lemma cut_sum {m n : ℕ} (h : m ≤ n) (f : ℕ → E) :
    (∑ d : Fin n, (if d.val < m then (1 : E) else 0) * f d.val) =
      ∑ d : Fin m, f d.val := by
  rw [Fin.sum_univ_eq_sum_range (fun a => (if a < m then (1 : E) else 0) * f a),
    Fin.sum_univ_eq_sum_range f]
  simp only [ite_mul, one_mul, zero_mul, ← sum_filter]
  have he : (range n).filter (fun a => a < m) = range m := by
    ext a
    simp only [mem_filter, mem_range]
    omega
  rw [he]

theorem truncated_det (τ : Row e ≃ Fin b) (β : J → E) (z : Row e → E)
    (hb : Function.Injective β) (hz : ∀ j, Function.Injective fun i => z ⟨j,i⟩)
    (hn : ∀ i, z i ≠ 0) (hk : ∀ j, e j ≤ k j) :
    ((system τ β z).truncated k).det ≠ 0 := by
  let M := (system τ β z).truncated k
  have hs : ∑ j, e j = b := by
    simpa [Row, Fintype.card_sigma] using Fintype.card_congr τ
  have ker (u : Row e → E) (hu : M *ᵥ u = 0) : u = 0 := by
    let v := u ∘ τ.symm
    have hv : v ∘ τ = u := by ext; simp [v]
    have all (j : J) (i : Fin (e j)) :
        ∑ d : Fin (e j), z ⟨j,i⟩ ^ (d.val+1) * jet (β j) v d.val = 0 := by
      have hi : (M *ᵥ (v ∘ τ)) ⟨j,i⟩ = 0 := by rw [hv,hu]; rfl
      unfold M Rows.truncated at hi
      rw [action] at hi
      simp only [RingHom.id_apply, mul_assoc] at hi
      rw [← cut_sum (hk j) (fun d => z ⟨j,i⟩ ^ (d+1) * jet (β j) v d)]
      exact hi
    have zeros (j : J) : (fun d : Fin (e j) => jet (β j) v d.val) = 0 :=
      local_injective _ (hz j) (fun i => hn ⟨j,i⟩) _ (all j)
    have he := hermite β hb e hs v (fun j i => congrFun (zeros j) i)
    rw [← hv, he]
    rfl
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det M).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v h
  apply sub_eq_zero.mp
  apply ker
  rw [mulVec_sub, h, sub_self]

theorem full_rank [Algebra E F] (τ : Row e ≃ Fin b) (β : J → E) (z : Row e → E)
    (hb : Function.Injective β) (hz : ∀ j, Function.Injective fun i => z ⟨j,i⟩)
    (hn : ∀ i, z i ≠ 0) (hk : ∀ j, e j ≤ k j) (x : F) (hx : x ≠ 0)
    (hd : width e k < (minpoly E x).natDegree) :
    ((system τ β z).scaled k (algebraMap E F) x).det ≠ 0 := by
  let g := system τ β z
  have hp : g.reduced k ≠ 0 := by
    intro h
    apply truncated_det τ β z hb hz hn hk
    rw [← g.constant hk, h, eval_zero]
  rw [Rows.factor _ hk]
  apply mul_ne_zero (pow_ne_zero _ hx)
  intro h
  have hdvd : minpoly E x ∣ g.reduced k := minpoly.dvd E x (by rw [aeval_def]; exact h)
  exact hd.not_ge ((natDegree_le_of_dvd hdvd hp).trans (g.degree_bound hk))

end PooledExposure
