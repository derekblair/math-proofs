import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field

/-!
# Walsh–Fourier analysis on `𝔽₂^ι`

The finite Fourier analysis used by the Green–Sanders theorem (`GreenSandersTheorem`), on the
vector space `V ι = ι → ZMod 2` for a finite index type `ι`:

* `dot`, `chi`: the pairing `r · x` and the characters `x ↦ (-1)^{r · x}`;
* `fhat f r = 𝔼ₓ f(x) (-1)^{r · x}` and the algebra norm `anorm f = Σ_r |f̂(r)|`
  (`inversion`, `abs_le_anorm`, `anorm_mul_le`, `anorm_comp_add`);
* `Sub`: a subgroup of `V ι`, given by its finite carrier, with its annihilator `ann`
  (`card_mul_card_ann`, `ann_ann`);
* `proj W f`: the part of `f` with frequencies in `W`, which is the average of `f` over the cosets
  of `ann W` (`fhat_proj`, `proj_eq_avg`, `anorm_proj_add_anorm_sub`).

Normalizations follow Green and Sanders: functions on `V ι` carry the uniform probability measure,
frequencies carry counting measure.
-/

namespace MathProofs.Erdos86.Barriers.GreenSanders

open Finset

/-- The vector space `𝔽₂^ι`. -/
abbrev V (ι : Type) := ι → ZMod 2

section ZModTwo

/-- Every element of `ZMod 2` is `0` or `1`. -/
lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- `a + a = 0` in `ZMod 2`. -/
lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_cases a with rfl | rfl <;> rfl

/-- `1 ≠ 0` in `ZMod 2`. -/
lemma zmod2_one_ne_zero : (1 : ZMod 2) ≠ 0 := by decide

end ZModTwo

section Vectors

variable {ι : Type}

/-- Every vector is its own negative: `x + x = 0`. -/
lemma add_self_V (x : V ι) : x + x = 0 := funext fun i => zmod2_add_self (x i)

/-- `x + y + y = x`. -/
lemma add_add_cancel_V (x y : V ι) : x + y + y = x := by
  rw [add_assoc, add_self_V, add_zero]

/-- `x + y = 0` exactly when `x = y`. -/
lemma add_eq_zero_iff_V {x y : V ι} : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    have := congrArg (· + y) h
    simpa [add_add_cancel_V] using this
  · rintro rfl
    exact add_self_V x

end Vectors

/-! ### The pairing and the characters -/

section Pairing

variable {ι : Type} [Fintype ι]

/-- The `𝔽₂`-bilinear pairing `r · x = Σᵢ rᵢ xᵢ`. -/
def dot (r x : V ι) : ZMod 2 := ∑ i, r i * x i

/-- The pairing is symmetric. -/
lemma dot_comm (r x : V ι) : dot r x = dot x r := by
  simp only [dot, mul_comm]

/-- The pairing is additive in its second argument. -/
lemma dot_add_right (r x y : V ι) : dot r (x + y) = dot r x + dot r y := by
  simp only [dot, Pi.add_apply, mul_add, sum_add_distrib]

/-- The pairing is additive in its first argument. -/
lemma dot_add_left (r s x : V ι) : dot (r + s) x = dot r x + dot s x := by
  simp only [dot, Pi.add_apply, add_mul, sum_add_distrib]

/-- `r · 0 = 0`. -/
@[simp] lemma dot_zero_right (r : V ι) : dot r 0 = 0 := by simp [dot]

/-- `0 · x = 0`. -/
@[simp] lemma dot_zero_left (x : V ι) : dot 0 x = 0 := by simp [dot]

/-- The sign `(-1)^a` of `a : 𝔽₂`. -/
def sgn (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

/-- `(-1)^0 = 1`. -/
@[simp] lemma sgn_zero : sgn 0 = 1 := by simp [sgn]

/-- `(-1)^1 = -1`. -/
@[simp] lemma sgn_one : sgn 1 = -1 := by simp [sgn]

/-- `sgn` turns sums into products. -/
lemma sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · simp
  · simp
  · simp
  · rw [zmod2_add_self]; simp

/-- `|sgn a| = 1`. -/
lemma abs_sgn (a : ZMod 2) : |sgn a| = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> simp

/-- `sgn a * sgn a = 1`. -/
lemma sgn_mul_self (a : ZMod 2) : sgn a * sgn a = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> simp

/-- The character `x ↦ (-1)^{r · x}`. -/
def chi (r x : V ι) : ℝ := sgn (dot r x)

/-- `χ_r(x) = χ_x(r)`. -/
lemma chi_comm (r x : V ι) : chi r x = chi x r := by
  rw [chi, chi, dot_comm]

/-- Each character is a homomorphism: `χ_r(x + y) = χ_r(x) χ_r(y)`. -/
lemma chi_add_right (r x y : V ι) : chi r (x + y) = chi r x * chi r y := by
  rw [chi, dot_add_right, sgn_add]; rfl

/-- `χ_{r + s}(x) = χ_r(x) χ_s(x)`. -/
lemma chi_add_left (r s x : V ι) : chi (r + s) x = chi r x * chi s x := by
  rw [chi, dot_add_left, sgn_add]; rfl

/-- The trivial character: `χ_0(x) = 1`. -/
@[simp] lemma chi_zero_left (x : V ι) : chi 0 x = 1 := by simp [chi]

/-- `χ_r(0) = 1`. -/
@[simp] lemma chi_zero_right (r : V ι) : chi r 0 = 1 := by simp [chi]

/-- `|χ_r(x)| = 1`. -/
lemma abs_chi (r x : V ι) : |chi r x| = 1 := abs_sgn _

/-- `χ_r(x)² = 1`. -/
lemma chi_mul_self (r x : V ι) : chi r x * chi r x = 1 := sgn_mul_self _

/-- `χ_r(x) = 1` when `r · x = 0`. -/
lemma chi_eq_one_of_dot {r x : V ι} (h : dot r x = 0) : chi r x = 1 := by
  rw [chi, h, sgn_zero]

/-- `χ_r(x) = -1` when `r · x ≠ 0`. -/
lemma chi_eq_neg_one_of_dot {r x : V ι} (h : dot r x ≠ 0) : chi r x = -1 := by
  simp [chi, sgn, h]

end Pairing

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Pairing with a standard basis vector reads off a coordinate. -/
lemma dot_single (r : V ι) (j : ι) : dot r (Pi.single j 1) = r j := by
  simp [dot, Pi.single_apply]

/-- The number of points of `V ι`, as a positive real. -/
lemma cardV_pos : (0 : ℝ) < Fintype.card (V ι) := by
  exact_mod_cast Fintype.card_pos

/-- `|V| ≠ 0`. -/
lemma cardV_ne_zero : (Fintype.card (V ι) : ℝ) ≠ 0 := cardV_pos.ne'

/-- **Orthogonality.** `Σₓ (-1)^{r · x}` is `|V|` if `r = 0` and `0` otherwise. -/
lemma sum_chi (r : V ι) :
    ∑ x, chi r x = if r = 0 then (Fintype.card (V ι) : ℝ) else 0 := by
  split_ifs with hr
  · subst hr
    simp
  · obtain ⟨j, hj⟩ : ∃ j, r j ≠ 0 := by
      by_contra h
      exact hr (funext fun j => by simpa using (not_exists.mp h) j)
    have hrj : r j = 1 := (zmod2_cases (r j)).resolve_left hj
    have hneg : chi r (Pi.single j 1) = -1 :=
      chi_eq_neg_one_of_dot (by rw [dot_single, hrj]; exact zmod2_one_ne_zero)
    have hshift : ∑ x, chi r (x + Pi.single j 1) = ∑ x, chi r x :=
      Fintype.sum_equiv (Equiv.addRight (Pi.single j (1 : ZMod 2) : V ι))
        (fun x => chi r (x + Pi.single j 1)) (fun x => chi r x)
        (fun _ => by simp only [Equiv.coe_addRight])
    simp only [chi_add_right, hneg, mul_neg, mul_one, sum_neg_distrib] at hshift
    linarith

/-- Orthogonality, summed over the first argument. -/
lemma sum_chi_left (x : V ι) :
    ∑ r, chi r x = if x = 0 then (Fintype.card (V ι) : ℝ) else 0 := by
  simp_rw [chi_comm _ x]
  exact sum_chi x

/-! ### The Fourier transform and the algebra norm -/

/-- The Fourier coefficient `f̂(r) = 𝔼ₓ f(x) (-1)^{r · x}`. -/
noncomputable def fhat (f : V ι → ℝ) (r : V ι) : ℝ :=
  (∑ x, f x * chi r x) / Fintype.card (V ι)

/-- The algebra (Wiener, spectral) norm `‖f‖_A = Σ_r |f̂(r)|`. -/
noncomputable def anorm (f : V ι → ℝ) : ℝ := ∑ r, |fhat f r|

/-- The algebra norm is nonnegative. -/
lemma anorm_nonneg (f : V ι → ℝ) : 0 ≤ anorm f := sum_nonneg fun _ _ => abs_nonneg _

/-- **Fourier inversion.** -/
lemma inversion (f : V ι → ℝ) (x : V ι) : ∑ r, fhat f r * chi r x = f x := by
  have key : ∀ y : V ι, ∑ r, chi r y * chi r x =
      if y = x then (Fintype.card (V ι) : ℝ) else 0 := by
    intro y
    simp_rw [← chi_add_right]
    rw [sum_chi_left]
    simp only [add_eq_zero_iff_V]
  calc ∑ r, fhat f r * chi r x
      = ∑ r, (∑ y, f y * chi r y * chi r x) / Fintype.card (V ι) := by
        refine sum_congr rfl fun r _ => ?_
        rw [fhat, div_mul_eq_mul_div, sum_mul]
    _ = (∑ r, ∑ y, f y * chi r y * chi r x) / Fintype.card (V ι) := by rw [sum_div]
    _ = (∑ y, ∑ r, f y * chi r y * chi r x) / Fintype.card (V ι) := by rw [sum_comm]
    _ = (∑ y, f y * ∑ r, chi r y * chi r x) / Fintype.card (V ι) := by
        simp only [mul_sum, mul_assoc]
    _ = f x := by
        simp only [key, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
        field_simp [cardV_ne_zero]

/-- Two functions with the same Fourier coefficients are equal. -/
lemma eq_of_fhat_eq {f g : V ι → ℝ} (h : ∀ r, fhat f r = fhat g r) : f = g := by
  funext x
  rw [← inversion f x, ← inversion g x]
  simp only [h]

/-- The Fourier coefficients of a finite character expansion are its coefficients. -/
lemma fhat_expansion (c : V ι → ℝ) (r : V ι) :
    fhat (fun x => ∑ s, c s * chi s x) r = c r := by
  have key : ∀ s : V ι, ∑ x, chi s x * chi r x =
      if s = r then (Fintype.card (V ι) : ℝ) else 0 := by
    intro s
    simp_rw [← chi_add_left]
    rw [sum_chi]
    simp only [add_eq_zero_iff_V]
  calc fhat (fun x => ∑ s, c s * chi s x) r
      = (∑ x, ∑ s, c s * chi s x * chi r x) / Fintype.card (V ι) := by
        rw [fhat]
        simp only [sum_mul]
    _ = (∑ s, c s * ∑ x, chi s x * chi r x) / Fintype.card (V ι) := by
        rw [sum_comm]
        simp only [mul_sum, mul_assoc]
    _ = c r := by
        simp only [key, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
        field_simp [cardV_ne_zero]

/-- The Fourier transform is additive. -/
lemma fhat_add (f g : V ι → ℝ) (r : V ι) :
    fhat (fun x => f x + g x) r = fhat f r + fhat g r := by
  simp only [fhat, add_mul, sum_add_distrib, add_div]

/-- The Fourier transform commutes with subtraction. -/
lemma fhat_sub (f g : V ι → ℝ) (r : V ι) :
    fhat (fun x => f x - g x) r = fhat f r - fhat g r := by
  simp only [fhat, sub_mul, sum_sub_distrib, sub_div]

/-- The Fourier transform commutes with scalar multiplication. -/
lemma fhat_const_mul (c : ℝ) (f : V ι → ℝ) (r : V ι) :
    fhat (fun x => c * f x) r = c * fhat f r := by
  simp only [fhat, mul_assoc, ← mul_sum, mul_div_assoc]

/-- The Fourier transform of a constant is supported at `0`. -/
lemma fhat_const (c : ℝ) (r : V ι) : fhat (fun _ => c) r = if r = 0 then c else 0 := by
  simp only [fhat, ← mul_sum, sum_chi, mul_ite, mul_zero]
  split_ifs
  · field_simp [cardV_ne_zero]
  · simp

/-- `|f(x)| ≤ ‖f‖_A`. -/
lemma abs_le_anorm (f : V ι → ℝ) (x : V ι) : |f x| ≤ anorm f := by
  rw [← inversion f x]
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  simp only [abs_mul, abs_chi, mul_one, anorm]

/-- The algebra norm is subadditive. -/
lemma anorm_add_le (f g : V ι → ℝ) : anorm (fun x => f x + g x) ≤ anorm f + anorm g := by
  simp only [anorm, fhat_add, ← sum_add_distrib]
  exact sum_le_sum fun r _ => abs_add_le _ _

/-- `‖f − g‖_A ≤ ‖f‖_A + ‖g‖_A`. -/
lemma anorm_sub_le (f g : V ι → ℝ) : anorm (fun x => f x - g x) ≤ anorm f + anorm g := by
  simp only [anorm, fhat_sub, ← sum_add_distrib]
  exact sum_le_sum fun r _ => abs_sub _ _

/-- `‖c f‖_A = |c| ‖f‖_A`. -/
lemma anorm_const_mul (c : ℝ) (f : V ι → ℝ) : anorm (fun x => c * f x) = |c| * anorm f := by
  simp only [anorm, fhat_const_mul, abs_mul, mul_sum]

/-- `‖c‖_A = |c|`. -/
lemma anorm_const (c : ℝ) : anorm (fun _ : V ι => c) = |c| := by
  simp only [anorm, fhat_const, apply_ite, abs_zero, sum_ite_eq', mem_univ, ite_true]

/-- `‖f − c‖_A ≤ ‖f‖_A + |c|`. -/
lemma anorm_sub_const_le (f : V ι → ℝ) (c : ℝ) :
    anorm (fun x => f x - c) ≤ anorm f + |c| := by
  have := anorm_sub_le f (fun _ => c)
  rwa [anorm_const] at this

/-- The Fourier transform of a product is the convolution of the transforms. -/
lemma fhat_mul (f g : V ι → ℝ) (r : V ι) :
    fhat (fun x => f x * g x) r = ∑ s, fhat f s * fhat g (s + r) := by
  have h1 : ∀ (c : ℝ) (s : V ι), c * fhat g (s + r) =
      (∑ x, c * chi s x * (g x * chi r x)) / Fintype.card (V ι) := by
    intro c s
    rw [fhat, mul_div_assoc', mul_sum]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [chi_add_left]
    ring
  calc fhat (fun x => f x * g x) r
      = (∑ x, (∑ s, fhat f s * chi s x) * (g x * chi r x)) / Fintype.card (V ι) := by
        rw [fhat]
        congr 1
        refine sum_congr rfl fun x _ => ?_
        rw [inversion]
        ring
    _ = (∑ s, ∑ x, fhat f s * chi s x * (g x * chi r x)) / Fintype.card (V ι) := by
        rw [sum_comm]
        simp only [sum_mul]
    _ = ∑ s, fhat f s * fhat g (s + r) := by
        rw [sum_div]
        exact sum_congr rfl fun s _ => (h1 (fhat f s) s).symm

/-- **The algebra norm is submultiplicative.** -/
lemma anorm_mul_le (f g : V ι → ℝ) : anorm (fun x => f x * g x) ≤ anorm f * anorm g := by
  simp only [anorm, fhat_mul]
  calc ∑ r, |∑ s, fhat f s * fhat g (s + r)|
      ≤ ∑ r, ∑ s, |fhat f s| * |fhat g (s + r)| := by
        refine sum_le_sum fun r _ => (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        simp only [abs_mul]
    _ = ∑ s, |fhat f s| * ∑ r, |fhat g (s + r)| := by
        rw [sum_comm]
        simp only [mul_sum]
    _ = (∑ s, |fhat f s|) * ∑ r, |fhat g r| := by
        rw [sum_mul]
        refine sum_congr rfl fun s _ => ?_
        congr 1
        have := Equiv.sum_comp (Equiv.addLeft s) (fun r => |fhat g r|)
        simpa only [Equiv.coe_addLeft] using this

/-- Translation multiplies Fourier coefficients by a sign. -/
lemma fhat_comp_add (f : V ι → ℝ) (y r : V ι) :
    fhat (fun x => f (x + y)) r = chi r y * fhat f r := by
  have h : ∑ x, f (x + y) * chi r x = ∑ x, f (x + y) * chi r (x + y) * chi r y := by
    refine sum_congr rfl fun x _ => ?_
    rw [mul_assoc, ← chi_add_right, add_add_cancel_V]
  have h2 : ∑ x, f (x + y) * chi r (x + y) = ∑ x, f x * chi r x := by
    have := Equiv.sum_comp (Equiv.addRight y) (fun x => f x * chi r x)
    simpa only [Equiv.coe_addRight] using this
  simp only [fhat]
  rw [h, ← sum_mul, h2]
  ring

/-- **The algebra norm is translation invariant.** -/
lemma anorm_comp_add (f : V ι → ℝ) (y : V ι) : anorm (fun x => f (x + y)) = anorm f := by
  simp only [anorm, fhat_comp_add, abs_mul, abs_chi, one_mul]

/-- `‖f‖_A ≤ Σₓ |f(x)|` (counting measure on the right). -/
lemma anorm_le_sum_abs (f : V ι → ℝ) : anorm f ≤ ∑ x, |f x| := by
  have h : ∀ r, |fhat f r| ≤ (∑ x, |f x|) / Fintype.card (V ι) := by
    intro r
    rw [fhat, abs_div, abs_of_pos cardV_pos]
    refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)) cardV_pos.le
    simp only [abs_mul, abs_chi, mul_one]
  calc anorm f ≤ ∑ _r : V ι, (∑ x, |f x|) / Fintype.card (V ι) := sum_le_sum fun r _ => h r
    _ = ∑ x, |f x| := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        field_simp [cardV_ne_zero]

/-! ### Subgroups and annihilators -/

/-- A subgroup of `V ι`, given by its finite carrier (closure under negation is automatic over
`𝔽₂`). -/
@[ext]
structure Sub (ι : Type) [Fintype ι] [DecidableEq ι] where
  /-- The elements of the subgroup. -/
  carrier : Finset (V ι)
  zero_mem : (0 : V ι) ∈ carrier
  add_mem : ∀ x ∈ carrier, ∀ y ∈ carrier, x + y ∈ carrier

namespace Sub

/-- A subgroup is nonempty. -/
lemma carrier_nonempty (H : Sub ι) : H.carrier.Nonempty := ⟨0, H.zero_mem⟩

/-- A subgroup has positive size. -/
lemma card_pos (H : Sub ι) : 0 < H.carrier.card := H.carrier_nonempty.card_pos

/-- Adding an element of `H` does not change membership in `H`. -/
lemma add_mem_iff (H : Sub ι) {x y : V ι} (hy : y ∈ H.carrier) :
    x + y ∈ H.carrier ↔ x ∈ H.carrier := by
  refine ⟨fun h => ?_, fun h => H.add_mem _ h _ hy⟩
  simpa [add_add_cancel_V] using H.add_mem _ h _ hy

/-- The whole space. -/
def top (ι : Type) [Fintype ι] [DecidableEq ι] : Sub ι where
  carrier := univ
  zero_mem := mem_univ _
  add_mem := fun _ _ _ _ => mem_univ _

/-- The intersection of two subgroups. -/
def inf (H K : Sub ι) : Sub ι where
  carrier := H.carrier ∩ K.carrier
  zero_mem := mem_inter.2 ⟨H.zero_mem, K.zero_mem⟩
  add_mem := fun _ hx _ hy => mem_inter.2
    ⟨H.add_mem _ (mem_inter.1 hx).1 _ (mem_inter.1 hy).1,
      K.add_mem _ (mem_inter.1 hx).2 _ (mem_inter.1 hy).2⟩

/-- The subgroup generated by `W` and one more vector `r`: `W ∪ (r + W)`. -/
def adjoin (W : Sub ι) (r : V ι) : Sub ι where
  carrier := univ.filter fun x => x ∈ W.carrier ∨ x + r ∈ W.carrier
  zero_mem := mem_filter.2 ⟨mem_univ _, Or.inl W.zero_mem⟩
  add_mem := by
    intro x hx y hy
    simp only [mem_filter, mem_univ, true_and] at hx hy ⊢
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Or.inl (W.add_mem _ hx _ hy)
    · right
      have := W.add_mem _ hx _ hy
      rwa [← add_assoc] at this
    · right
      have := W.add_mem _ hx _ hy
      rwa [add_right_comm] at this
    · left
      have := W.add_mem _ hx _ hy
      rwa [add_add_add_comm, add_self_V, add_zero] at this

/-- `W` lies in the subgroup generated by `W` and `r`. -/
lemma subset_adjoin (W : Sub ι) (r : V ι) : W.carrier ⊆ (W.adjoin r).carrier := fun _ hx =>
  mem_filter.2 ⟨mem_univ _, Or.inl hx⟩

/-- The hyperplane `{x : r · x = 0}`. -/
def perp (r : V ι) : Sub ι where
  carrier := univ.filter fun x => dot r x = 0
  zero_mem := mem_filter.2 ⟨mem_univ _, dot_zero_right r⟩
  add_mem := fun x hx y hy => by
    simp only [mem_filter, mem_univ, true_and] at hx hy ⊢
    rw [dot_add_right, hx, hy, add_zero]

end Sub

/-- The annihilator `H^⊥ = {r : r · h = 0 for all h ∈ H}`. -/
def ann (H : Sub ι) : Sub ι where
  carrier := univ.filter fun r => ∀ h ∈ H.carrier, dot r h = 0
  zero_mem := mem_filter.2 ⟨mem_univ _, fun h _ => dot_zero_left h⟩
  add_mem := by
    intro x hx y hy
    simp only [mem_filter, mem_univ, true_and] at hx hy ⊢
    intro h hh
    rw [dot_add_left, hx h hh, hy h hh, add_zero]

/-- Membership in the annihilator. -/
lemma mem_ann {H : Sub ι} {r : V ι} : r ∈ (ann H).carrier ↔ ∀ h ∈ H.carrier, dot r h = 0 := by
  simp [ann]

/-- **Orthogonality over a subgroup.** -/
lemma sum_chi_sub (H : Sub ι) (r : V ι) :
    ∑ h ∈ H.carrier, chi r h = if r ∈ (ann H).carrier then (H.carrier.card : ℝ) else 0 := by
  split_ifs with hr
  · rw [mem_ann] at hr
    rw [sum_congr rfl fun h hh => chi_eq_one_of_dot (hr h hh)]
    simp
  · rw [mem_ann] at hr
    obtain ⟨h₀, hh₀, hne⟩ := not_forall₂.mp hr
    have hneg : chi r h₀ = -1 := chi_eq_neg_one_of_dot hne
    have hshift : ∑ h ∈ H.carrier, chi r h = ∑ h ∈ H.carrier, chi r (h + h₀) := by
      refine sum_nbij' (fun h => h + h₀) (fun h => h + h₀) (fun h hh => H.add_mem _ hh _ hh₀)
        (fun h hh => H.add_mem _ hh _ hh₀) (fun h _ => add_add_cancel_V h h₀)
        (fun h _ => add_add_cancel_V h h₀) (fun h _ => ?_)
      rw [add_add_cancel_V]
    simp only [chi_add_right, hneg, mul_neg, mul_one, sum_neg_distrib] at hshift
    linarith

/-- `|H| · |H^⊥| = |V|`. -/
lemma card_mul_card_ann (H : Sub ι) :
    H.carrier.card * (ann H).carrier.card = Fintype.card (V ι) := by
  have h1 : ∑ x : V ι, ∑ h ∈ H.carrier, chi h x = Fintype.card (V ι) := by
    rw [sum_comm]
    simp only [sum_chi]
    rw [sum_ite_eq' H.carrier (0 : V ι)]
    simp [H.zero_mem]
  have h2 : ∑ x : V ι, ∑ h ∈ H.carrier, chi h x =
      (H.carrier.card : ℝ) * (ann H).carrier.card := by
    simp_rw [chi_comm _ _]
    simp only [sum_chi_sub]
    rw [← sum_filter]
    simp [ann, mul_comm]
  exact_mod_cast h2.symm.trans h1

/-- The annihilator has positive size. -/
lemma card_ann_pos (H : Sub ι) : 0 < (ann H).carrier.card := (ann H).card_pos

/-- **Double annihilator.** -/
lemma ann_ann (H : Sub ι) : ann (ann H) = H := by
  have hsub : H.carrier ⊆ (ann (ann H)).carrier := by
    intro h hh
    rw [mem_ann]
    intro r hr
    rw [dot_comm]
    exact mem_ann.1 hr h hh
  have hcard : (ann (ann H)).carrier.card = H.carrier.card := by
    have e1 := card_mul_card_ann H
    have e2 := card_mul_card_ann (ann H)
    have hpos := card_ann_pos H
    have : (ann H).carrier.card * (ann (ann H)).carrier.card =
        (ann H).carrier.card * H.carrier.card := by
      rw [e2, mul_comm, e1]
    exact Nat.eq_of_mul_eq_mul_left hpos this
  ext x
  constructor
  · intro hx
    have := eq_of_subset_of_card_le hsub hcard.le
    rw [this]; exact hx
  · intro hx; exact hsub hx

/-- The annihilator reverses inclusion. -/
lemma ann_anti {H K : Sub ι} (h : H.carrier ⊆ K.carrier) : (ann K).carrier ⊆ (ann H).carrier :=
  fun _ hr => mem_ann.2 fun x hx => mem_ann.1 hr x (h hx)

/-- A hyperplane section of a subgroup keeps at least half of it. -/
lemma card_inf_perp (H : Sub ι) (r : V ι) :
    H.carrier.card ≤ 2 * (H.inf (Sub.perp r)).carrier.card := by
  have hsum := sum_chi_sub H r
  have hnn : 0 ≤ ∑ h ∈ H.carrier, chi r h := by
    rw [hsum]; split_ifs <;> positivity
  have hsplit : ∑ h ∈ H.carrier, chi r h =
      2 * ((H.carrier.filter fun x => dot r x = 0).card : ℝ) - H.carrier.card := by
    have hc : ∀ h, chi r h = 2 * (if dot r h = 0 then (1 : ℝ) else 0) - 1 := by
      intro h
      by_cases hd : dot r h = 0
      · rw [chi_eq_one_of_dot hd]; simp [hd]; norm_num
      · rw [chi_eq_neg_one_of_dot hd]; simp [hd]
    simp only [hc, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, nsmul_eq_mul, mul_one]
  have hinf : (H.inf (Sub.perp r)).carrier = H.carrier.filter fun x => dot r x = 0 := by
    ext x; simp [Sub.inf, Sub.perp]
  rw [hinf]
  have : (H.carrier.card : ℝ) ≤ 2 * ((H.carrier.filter fun x => dot r x = 0).card : ℝ) := by
    linarith
  exact_mod_cast this

/-- The annihilator of `W` with `r` adjoined is that of `W` cut by the hyperplane `r^⊥`. -/
lemma ann_adjoin (W : Sub ι) (r : V ι) : (ann (W.adjoin r)).carrier =
    ((ann W).inf (Sub.perp r)).carrier := by
  ext x
  simp only [mem_ann, Sub.adjoin, Sub.inf, Sub.perp, mem_filter, mem_univ, true_and, mem_inter]
  constructor
  · intro h
    refine ⟨fun w hw => h w (Or.inl hw), ?_⟩
    have h0 := h r (Or.inr (by rw [add_self_V]; exact W.zero_mem))
    rwa [dot_comm] at h0
  · rintro ⟨hW, hr⟩ y hy
    rcases hy with hy | hy
    · exact hW y hy
    · have := hW _ hy
      rw [dot_add_right, dot_comm x r, hr, add_zero] at this
      exact this

/-- Adjoining one vector at most halves the annihilator. -/
lemma card_ann_adjoin (W : Sub ι) (r : V ι) :
    (ann W).carrier.card ≤ 2 * (ann (W.adjoin r)).carrier.card := by
  rw [ann_adjoin]
  exact card_inf_perp _ _

/-- The Fourier coefficients of the indicator of a subgroup. -/
lemma fhat_indicator (H : Sub ι) (r : V ι) :
    fhat (fun x => if x ∈ H.carrier then (1 : ℝ) else 0) r =
      if r ∈ (ann H).carrier then (H.carrier.card : ℝ) / Fintype.card (V ι) else 0 := by
  rw [fhat]
  simp only [ite_mul, one_mul, zero_mul]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_chi_sub]
  split_ifs <;> simp

/-- The indicator of a subgroup has algebra norm one. -/
lemma anorm_indicator (H : Sub ι) :
    anorm (fun x => if x ∈ H.carrier then (1 : ℝ) else 0) = 1 := by
  simp only [anorm, fhat_indicator, apply_ite, abs_zero]
  rw [← sum_filter]
  have hc := card_mul_card_ann H
  have : ((univ.filter fun r => r ∈ (ann H).carrier)) = (ann H).carrier := by
    ext; simp
  rw [this, sum_const, nsmul_eq_mul,
    abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  rw [mul_div_assoc', div_eq_one_iff_eq cardV_ne_zero]
  exact_mod_cast (by rw [mul_comm]; exact hc)

/-! ### Projections onto frequency subgroups -/

/-- The part of `f` with frequencies in `W`. -/
noncomputable def proj (W : Sub ι) (f : V ι → ℝ) (x : V ι) : ℝ :=
  ∑ r ∈ W.carrier, fhat f r * chi r x

/-- `proj W f` keeps the Fourier coefficients of `f` on `W` and kills the rest. -/
lemma fhat_proj (W : Sub ι) (f : V ι → ℝ) (r : V ι) :
    fhat (proj W f) r = if r ∈ W.carrier then fhat f r else 0 := by
  have h : proj W f = fun x => ∑ s, (if s ∈ W.carrier then fhat f s else 0) * chi s x := by
    funext x
    simp only [proj, ite_mul, zero_mul]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  rw [h, fhat_expansion]

/-- `proj W f` is the average of `f` over the cosets of `W^⊥`. -/
lemma proj_eq_avg (W : Sub ι) (f : V ι → ℝ) (x : V ι) :
    proj W f x = (∑ h ∈ (ann W).carrier, f (x + h)) / (ann W).carrier.card := by
  have key : ∀ y : V ι, ∑ r ∈ W.carrier, chi r y * chi r x =
      if y + x ∈ (ann W).carrier then (W.carrier.card : ℝ) else 0 := by
    intro y
    simp_rw [← chi_add_right, chi_comm _ (y + x)]
    exact sum_chi_sub W (y + x)
  have h1 : proj W f x = (∑ y, f y * ∑ r ∈ W.carrier, chi r y * chi r x) /
      Fintype.card (V ι) := by
    simp only [proj, fhat, div_mul_eq_mul_div, ← sum_div, sum_mul, mul_sum]
    rw [sum_comm]
    simp only [mul_assoc]
  have h2 : ∑ y, f y * ∑ r ∈ W.carrier, chi r y * chi r x =
      W.carrier.card * ∑ h ∈ (ann W).carrier, f (x + h) := by
    simp only [key, mul_ite, mul_zero]
    rw [← sum_filter, mul_sum]
    refine sum_nbij' (fun y => y + x) (fun h => x + h) (fun y hy => ?_) (fun h hh => ?_)
      (fun y _ => ?_) (fun h _ => ?_) (fun y _ => ?_)
    · exact (mem_filter.1 hy).2
    · refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rwa [add_comm x h, add_add_cancel_V]
    · rw [add_comm y x, ← add_assoc, add_self_V, zero_add]
    · rw [add_comm x h, add_add_cancel_V]
    · rw [show x + (y + x) = y by rw [add_comm y x, ← add_assoc, add_self_V, zero_add], mul_comm]
  have hc : (W.carrier.card : ℝ) * (ann W).carrier.card = Fintype.card (V ι) := by
    exact_mod_cast card_mul_card_ann W
  have hpos : (0 : ℝ) < (ann W).carrier.card := by exact_mod_cast card_ann_pos W
  have hW : (0 : ℝ) < W.carrier.card := by exact_mod_cast W.card_pos
  rw [h1, h2, ← hc]
  field_simp

/-- Averaging does not increase a uniform bound. -/
lemma abs_proj_le (W : Sub ι) {f : V ι → ℝ} {B : ℝ} (hB : ∀ y, |f y| ≤ B) (x : V ι) :
    |proj W f x| ≤ B := by
  rw [proj_eq_avg]
  have hpos : (0 : ℝ) < (ann W).carrier.card := by exact_mod_cast card_ann_pos W
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  calc |∑ h ∈ (ann W).carrier, f (x + h)| ≤ ∑ h ∈ (ann W).carrier, |f (x + h)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _h ∈ (ann W).carrier, B := sum_le_sum fun h _ => hB _
    _ = B * (ann W).carrier.card := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- `proj W f` is constant on the cosets of `W^⊥`. -/
lemma proj_add_of_mem_ann (W : Sub ι) (f : V ι → ℝ) (x : V ι) {h : V ι}
    (hh : h ∈ (ann W).carrier) : proj W f (x + h) = proj W f x := by
  simp only [proj]
  refine sum_congr rfl fun r hr => ?_
  rw [chi_add_right,
    chi_eq_one_of_dot (r := r) (x := h) (by rw [dot_comm]; exact mem_ann.1 hh r hr), mul_one]

/-- `f − proj W f` keeps the Fourier coefficients of `f` off `W`. -/
lemma fhat_sub_proj (W : Sub ι) (f : V ι → ℝ) (r : V ι) :
    fhat (fun x => f x - proj W f x) r = if r ∈ W.carrier then 0 else fhat f r := by
  rw [fhat_sub, fhat_proj]
  split_ifs <;> simp

/-- The two parts of `f` have disjoint Fourier supports, so their algebra norms add up. -/
lemma anorm_proj_add_anorm_sub (W : Sub ι) (f : V ι → ℝ) :
    anorm (proj W f) + anorm (fun x => f x - proj W f x) = anorm f := by
  simp only [anorm, fhat_proj, fhat_sub_proj, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  split_ifs <;> simp

/-- Projection does not increase the algebra norm. -/
lemma anorm_proj_le (W : Sub ι) (f : V ι → ℝ) : anorm (proj W f) ≤ anorm f := by
  have h := anorm_proj_add_anorm_sub W f
  have := anorm_nonneg (fun x => f x - proj W f x)
  linarith

/-- Projecting twice onto nested frequency subgroups. -/
lemma proj_proj {W W' : Sub ι} (h : W.carrier ⊆ W'.carrier) (f : V ι → ℝ) :
    proj W (proj W' f) = proj W f := by
  refine eq_of_fhat_eq fun r => ?_
  rw [fhat_proj, fhat_proj, fhat_proj]
  by_cases hr : r ∈ W.carrier
  · simp [hr, h hr]
  · simp [hr]

/-- A constant is its own projection. -/
lemma proj_const (W : Sub ι) (c : ℝ) : proj W (fun _ => c) = fun _ => c := by
  refine eq_of_fhat_eq fun r => ?_
  rw [fhat_proj, fhat_const]
  by_cases hr : r = 0
  · simp [hr, W.zero_mem]
  · simp [hr]

/-- Projection commutes with subtracting a constant. -/
lemma proj_sub_const (W : Sub ι) (f : V ι → ℝ) (c : ℝ) :
    proj W (fun x => f x - c) = fun x => proj W f x - c := by
  refine eq_of_fhat_eq fun r => ?_
  simp only [fhat_proj, fhat_sub, fhat_const]
  by_cases hr : r = 0
  · simp [hr, W.zero_mem]
  · simp [hr]

end MathProofs.Erdos86.Barriers.GreenSanders
