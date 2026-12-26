import MathProofs.HasseStarForest.FiniteFieldQuadrature

/-! Counting interpretation of tensor quadrature. A grid point has exactly
as many witnesses as the least nonnegative residue of its weighted value. -/
namespace FiniteFieldQuadrature

open Finset

variable {I : Type} [Fintype I] [DecidableEq I] {p n : ℕ} [Fact p.Prime]

noncomputable def gridValue (n : ℕ) (f : MvPolynomial I (ZMod p)) (x : I → ℕ) :=
  (∏ i, weight p n (x i)) * MvPolynomial.eval (fun i => (x i : ZMod p)) f

def Witness (n : ℕ) (f : MvPolynomial I (ZMod p)) :=
  (x : ↥(Fintype.piFinset (fun _ : I => range n))) × Fin (gridValue n f x.val).val

theorem witness_count (hp : n < p) (f : MvPolynomial I (ZMod p))
    (hf : ∀ a ∈ f.support, ∀ i, a i < n) :
    (Nat.card (Witness n f) : ZMod p) = cubeMoment f := by
  classical
  rw [mvPolynomialQuadrature hp f hf]
  unfold Witness
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.cast_sum]
  trans ∑ x : ↥(Fintype.piFinset (fun _ : I => range n)), gridValue n f x.val
  · apply sum_congr rfl
    intro x _
    rw [Fintype.card_fin, ZMod.natCast_zmod_val]
  · simpa only [gridValue, Finset.attach_eq_univ] using
      (Finset.sum_attach (Fintype.piFinset (fun _ : I => range n)) (gridValue n f))

/-- The extra block is indexed by none. The other blocks are indexed by
the coordinates. Each witness sets one bit in every block. -/
def label {f : MvPolynomial I (ZMod p)} (w : Witness n f) : Option I → ℕ
  | none => w.2.val
  | some i => w.1.val i

def bits {f : MvPolynomial I (ZMod p)} (w : Witness n f) : Finset (Option I × ℕ) :=
  univ.image fun i => (i, label w i)

theorem hamming {f : MvPolynomial I (ZMod p)} (w : Witness n f) :
    (bits w).card = Fintype.card I + 1 := by
  unfold bits
  rw [card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e), card_univ,
    Fintype.card_option]

theorem bits_injective (f : MvPolynomial I (ZMod p)) :
    Function.Injective (bits (n := n) (f := f)) := by
  intro u v huv
  have eq (i : Option I) : label u i = label v i := by
    have h : (i, label u i) ∈ bits v := huv ▸ (show (i, label u i) ∈ bits u from
      mem_image.mpr ⟨i, mem_univ _, rfl⟩)
    obtain ⟨j, _, hj⟩ := mem_image.mp h
    have eji : j = i := congrArg Prod.fst hj
    subst j
    exact congrArg Prod.snd hj.symm
  rcases u with ⟨x, a⟩
  rcases v with ⟨y, b⟩
  have ex : x = y := Subtype.ext (funext fun i => eq (some i))
  subst y
  have ea : a = b := Fin.ext (eq none)
  subst b
  rfl

end FiniteFieldQuadrature
