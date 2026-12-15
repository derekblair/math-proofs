import MathProofs.Erdos86.Barriers.LinearForms
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# PROOF.md Theorem 7: the quadratic bias lemma

Vertices `x ⊆ [n]` are identified with their indicator vectors `vec x ∈ F₂^n`. Let `q` be a
quadratic function on `F₂^n` with polar form `(u, v) ↦ u ⬝ M v` (`IsPolar q M`), where `M` has
rank `d`.

* Bias (`sq_sum_sgn_le`, `card_ker_mul`): `(Σ_v (-1)^{q(v)})^2 ≤ 2^n |ker M| = 4^n / 2^d`. Square,
  substitute `(u, v) = (u, u + h)`, and sum the linear character `u ↦ (-1)^{u ⬝ M h}`, which
  vanishes unless `M h = 0`.
* Factoring (`exists_factor`): `q = λ + F(ℓ_1, …, ℓ_d)` for linear forms `λ, ℓ_1, …, ℓ_d`. On the
  radical `ker M`, `q - q(0)` is linear; extend it to a linear form `λ`. Then `q - λ` is constant
  on the cosets of `ker M`, which are the fibres of the coordinates `ℓ_t` of `M v` in a basis of
  the range of `M`.
* Directions (`exists_dirFun_of_quadratic`): erasing coordinate `i` makes the edge predicate of a
  quadratic direction `i` a quadratic function on `F₂^n`. If the direction retains at least
  `(1/2 + η) 2^{n-1}` edges, its bias is at least `2η`, so `2^d (2η)^2 ≤ 1`, and it is a Boolean
  function of `d + 1` linear forms.
-/

namespace MathProofs.Erdos86.Barriers

open Finset Matrix

namespace QuadraticBias

open TransitiveExact LinearForms

variable {n : ℕ}

/-! ### Signs and linear characters -/

/-- In `F₂`, `a + a = 0`. -/
theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_cases a with h | h <;> rw [h] <;> decide

/-- The sign `(-1)^z` of `z ∈ F₂`. -/
def sgn (z : ZMod 2) : ℤ := if z = 0 then 1 else -1

/-- `(-1)^{a + b} = (-1)^a (-1)^b`. -/
theorem sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  rcases zmod2_cases a with h | h <;> rcases zmod2_cases b with h' | h' <;> rw [h, h'] <;> decide

/-- `(-1)^1 = -1`. -/
theorem sgn_one : sgn 1 = -1 := by decide

/-- Signs are at most `1`. -/
theorem sgn_le_one (z : ZMod 2) : sgn z ≤ 1 := by
  unfold sgn
  split_ifs <;> norm_num

/-- **Linear characters.** `Σ_v (-1)^{w ⬝ v}` is `2^n` if `w = 0` and `0` otherwise. -/
theorem sum_sgn_dotProduct (w : Fin n → ZMod 2) :
    ∑ v : Fin n → ZMod 2, sgn (w ⬝ᵥ v) = if w = 0 then 2 ^ n else 0 := by
  split_ifs with hw
  · subst hw
    simp [sgn, ZMod.card]
  · obtain ⟨m, hm⟩ := Function.ne_iff.1 hw
    have hm1 : w m = 1 := (zmod2_cases (w m)).resolve_left hm
    have hflip : ∀ v : Fin n → ZMod 2, sgn (w ⬝ᵥ (v + Pi.single m 1)) = -sgn (w ⬝ᵥ v) := by
      intro v
      rw [dotProduct_add, dotProduct_single, hm1, mul_one, sgn_add, sgn_one, mul_neg_one]
    have h := Fintype.sum_equiv (Equiv.addRight (Pi.single m (1 : ZMod 2)))
      (fun v => sgn (w ⬝ᵥ (v + Pi.single m 1))) (fun v => sgn (w ⬝ᵥ v)) fun v => by
        rw [Equiv.coe_addRight]
    simp only [hflip, sum_neg_distrib] at h
    linarith

/-! ### Quadratic functions: bias and factoring -/

/-- `q` is quadratic on `F₂^n` with polar form `(u, v) ↦ u ⬝ M v`. -/
def IsPolar (q : (Fin n → ZMod 2) → ZMod 2) (M : Matrix (Fin n) (Fin n) (ZMod 2)) : Prop :=
  ∀ u v, q (u + v) = q u + q v + q 0 + u ⬝ᵥ (M *ᵥ v)

/-- **Bias.** `(Σ_v (-1)^{q(v)})^2 ≤ 2^n |ker M|`. -/
theorem sq_sum_sgn_le {q : (Fin n → ZMod 2) → ZMod 2} {M : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hq : IsPolar q M) :
    (∑ v, sgn (q v)) ^ 2 ≤ 2 ^ n * (univ.filter fun h : Fin n → ZMod 2 => M *ᵥ h = 0).card := by
  have key : ∀ u h : Fin n → ZMod 2,
      sgn (q u) * sgn (q (u + h)) = sgn (q h + q 0) * sgn ((M *ᵥ h) ⬝ᵥ u) := by
    intro u h
    rw [← sgn_add, ← sgn_add, hq, dotProduct_comm u]
    congr 1
    linear_combination zmod2_add_self (q u)
  calc (∑ v, sgn (q v)) ^ 2 = ∑ u, ∑ v, sgn (q u) * sgn (q v) := by rw [sq, sum_mul_sum]
    _ = ∑ u, ∑ h, sgn (q u) * sgn (q (u + h)) := by
        refine sum_congr rfl fun u _ => ?_
        exact (Fintype.sum_equiv (Equiv.addLeft u) _ _ fun h => rfl).symm
    _ = ∑ u, ∑ h, sgn (q h + q 0) * sgn ((M *ᵥ h) ⬝ᵥ u) := by simp only [key]
    _ = ∑ h, sgn (q h + q 0) * ∑ u, sgn ((M *ᵥ h) ⬝ᵥ u) := by
        rw [sum_comm]
        simp only [mul_sum]
    _ = ∑ h, sgn (q h + q 0) * (if M *ᵥ h = 0 then (2 : ℤ) ^ n else 0) := by
        simp only [sum_sgn_dotProduct]
    _ ≤ ∑ h, (if M *ᵥ h = 0 then (2 : ℤ) ^ n else 0) := sum_le_sum fun h _ => by
        split_ifs
        · have h1 := sgn_le_one (q h + q 0)
          have h2 : (0 : ℤ) < 2 ^ n := by positivity
          nlinarith
        · simp
    _ = 2 ^ n * (univ.filter fun h : Fin n → ZMod 2 => M *ᵥ h = 0).card := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

/-- **Rank–nullity.** `|ker M| 2^{rank M} = 2^n`. -/
theorem card_ker_mul {c : ℕ} (M : Matrix (Fin c) (Fin n) (ZMod 2)) :
    (univ.filter fun h : Fin n → ZMod 2 => M *ᵥ h = 0).card *
      2 ^ Module.finrank (ZMod 2) (LinearMap.range M.mulVecLin) = 2 ^ n := by
  have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  have h1 : Nat.card (LinearMap.ker M.mulVecLin) =
      2 ^ Module.finrank (ZMod 2) (LinearMap.ker M.mulVecLin) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  have h2 : Nat.card (LinearMap.ker M.mulVecLin) =
      (univ.filter fun h : Fin n → ZMod 2 => M *ᵥ h = 0).card := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun h => by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply])
  rw [← h2, h1, ← pow_add, add_comm, hrn]

/-- A linear form on `F₂^n` is the dot product with its values on the unit vectors. -/
theorem linearMap_eq_dotProduct (f : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) (v : Fin n → ZMod 2) :
    f v = (fun j => f fun k => if j = k then 1 else 0) ⬝ᵥ v := by
  rw [LinearMap.pi_apply_eq_sum_univ f v, dotProduct_comm]
  simp only [dotProduct, smul_eq_mul]

/-- **Factoring.** A quadratic `q` whose polar form has rank `d` is `λ + F(ℓ_1, …, ℓ_d)` for
linear forms `λ, ℓ_1, …, ℓ_d`. -/
theorem exists_factor {q : (Fin n → ZMod 2) → ZMod 2} {M : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hq : IsPolar q M) :
    ∃ (l : Fin n → ZMod 2)
      (ℓ : Fin (Module.finrank (ZMod 2) (LinearMap.range M.mulVecLin)) → Fin n → ZMod 2)
      (F : (Fin (Module.finrank (ZMod 2) (LinearMap.range M.mulVecLin)) → ZMod 2) → ZMod 2),
      ∀ v, q v = l ⬝ᵥ v + F fun t => ℓ t ⬝ᵥ v := by
  classical
  have hker : ∀ h : LinearMap.ker M.mulVecLin, M *ᵥ (h : Fin n → ZMod 2) = 0 := fun h => by
    simpa only [Matrix.mulVecLin_apply] using LinearMap.mem_ker.1 h.2
  -- `q - q(0)` is linear on the radical; extend it to a linear form `lam`.
  let φ : LinearMap.ker M.mulVecLin →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun h => q h + q 0
      map_add' := fun h h' => by
        show q ((h : Fin n → ZMod 2) + h') + q 0 = q h + q 0 + (q h' + q 0)
        rw [hq, hker h', dotProduct_zero]
        ring
      map_smul' := fun c h => by
        rcases zmod2_cases c with rfl | rfl
        · simp [zmod2_add_self]
        · simp }
  obtain ⟨lam, hlam⟩ := LinearMap.exists_extend (K := ZMod 2) φ
  have hlamK : ∀ h : LinearMap.ker M.mulVecLin, lam h = q h + q 0 := fun h =>
    LinearMap.congr_fun hlam h
  -- Coordinates `ℓf t v` of `M v` in a basis of the range.
  let b := Module.finBasis (ZMod 2) (LinearMap.range M.mulVecLin)
  let ℓf : Fin (Module.finrank (ZMod 2) (LinearMap.range M.mulVecLin)) →
      (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 := fun t => (b.coord t).comp M.mulVecLin.rangeRestrict
  -- `q + lam` is constant on the fibres of the coordinates.
  have hfib : ∀ v v' : Fin n → ZMod 2, (∀ t, ℓf t v = ℓf t v') → q v + lam v = q v' + lam v' := by
    intro v v' h
    have hrr : M.mulVecLin.rangeRestrict v = M.mulVecLin.rangeRestrict v' :=
      b.ext_elem fun t => by simpa [ℓf, Module.Basis.coord_apply] using h t
    have hmem : v + v' ∈ LinearMap.ker M.mulVecLin := by
      rw [← LinearMap.ker_rangeRestrict, LinearMap.mem_ker, map_add, hrr, ← map_add,
        add_self_zero, map_zero]
    have hk := hlamK ⟨v + v', hmem⟩
    have hk0 := hker ⟨v + v', hmem⟩
    simp only at hk hk0
    have hv' : v' = v + (v + v') := by rw [← add_assoc, add_self_zero, zero_add]
    rw [hv', hq, map_add, hk, hk0, dotProduct_zero]
    linear_combination -zmod2_add_self (q (v + v')) - zmod2_add_self (q 0)
  let ℓ : Fin (Module.finrank (ZMod 2) (LinearMap.range M.mulVecLin)) → Fin n → ZMod 2 :=
    fun t j => ℓf t fun k => if j = k then 1 else 0
  let coords : (Fin n → ZMod 2) → Fin (Module.finrank (ZMod 2) (LinearMap.range M.mulVecLin)) →
      ZMod 2 := fun v t => ℓ t ⬝ᵥ v
  refine ⟨fun j => lam fun k => if j = k then 1 else 0, ℓ,
    fun w => q (Function.invFun coords w) + lam (Function.invFun coords w), fun v => ?_⟩
  have hinv : coords (Function.invFun coords (coords v)) = coords v :=
    Function.invFun_eq ⟨v, rfl⟩
  have hc : ∀ t, ℓf t (Function.invFun coords (coords v)) = ℓf t v := fun t => by
    rw [linearMap_eq_dotProduct (ℓf t), linearMap_eq_dotProduct (ℓf t) v]
    exact congrFun hinv t
  show q v = (fun j => lam fun k => if j = k then 1 else 0) ⬝ᵥ v +
    (q (Function.invFun coords (coords v)) + lam (Function.invFun coords (coords v)))
  rw [hfib _ _ hc, ← linearMap_eq_dotProduct lam]
  linear_combination -zmod2_add_self (lam v)

/-! ### The quadratic edge predicates -/

/-- The quadratic function `c₀ + c ⬝ v + v ⬝ U v` on `F₂^n`. -/
def qv (c₀ : ZMod 2) (c : Fin n → ZMod 2) (U : Matrix (Fin n) (Fin n) (ZMod 2))
    (v : Fin n → ZMod 2) : ZMod 2 :=
  c₀ + c ⬝ᵥ v + v ⬝ᵥ (U *ᵥ v)

/-- `c₀ + c ⬝ v + v ⬝ U v` has polar form `(u, v) ↦ u ⬝ (U + Uᵀ) v`. -/
theorem isPolar_qv (c₀ : ZMod 2) (c : Fin n → ZMod 2) (U : Matrix (Fin n) (Fin n) (ZMod 2)) :
    IsPolar (qv c₀ c U) (U + Uᵀ) := by
  intro u v
  have h0 : qv c₀ c U 0 = c₀ := by simp [qv]
  have hT : u ⬝ᵥ (Uᵀ *ᵥ v) = v ⬝ᵥ (U *ᵥ u) := by
    rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
  rw [h0]
  simp only [qv, dotProduct_add, add_dotProduct, mulVec_add, add_mulVec, hT]
  linear_combination -zmod2_add_self c₀

/-- Precomposing with a linear map keeps a function quadratic. -/
theorem IsPolar.comp {q : (Fin n → ZMod 2) → ZMod 2} {M : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hq : IsPolar q M) (P : Matrix (Fin n) (Fin n) (ZMod 2)) :
    IsPolar (fun v => q (P *ᵥ v)) (Pᵀ * M * P) := by
  intro u v
  simp only [mulVec_add, mulVec_zero]
  rw [hq, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose, dotProduct_comm u,
    ← dotProduct_mulVec, dotProduct_comm (P *ᵥ u)]

/-- The indicator vector of a vertex. -/
def vec (x : Finset (Fin n)) : Fin n → ZMod 2 :=
  fun j => if j ∈ x then 1 else 0

/-- Linear forms are dot products with indicator vectors. -/
theorem dotProduct_vec (c : Fin n → ZMod 2) (x : Finset (Fin n)) : c ⬝ᵥ vec x = linForm c x := by
  simp only [dotProduct, vec, mul_ite, mul_one, mul_zero, linForm]
  rw [sum_ite_mem, univ_inter]

/-- Vertices are their indicator vectors. -/
def vecEquiv : Finset (Fin n) ≃ (Fin n → ZMod 2) where
  toFun := vec
  invFun v := univ.filter fun j => v j = 1
  left_inv x := by
    ext j
    by_cases hj : j ∈ x <;> simp [vec, hj]
  right_inv v := by
    funext j
    rcases zmod2_cases (v j) with h | h <;> simp [vec, h]

/-- The strictly upper triangular matrix `U_{jk} = [j < k] Q_{jk}`. -/
def upper (Q : Fin n → Fin n → ZMod 2) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  fun j k => if j < k then Q j k else 0

/-- `quadForm` is the quadratic function `c₀ + c ⬝ v + v ⬝ U v` at indicator vectors. -/
theorem quadForm_eq (c₀ : ZMod 2) (c : Fin n → ZMod 2) (Q : Fin n → Fin n → ZMod 2)
    (x : Finset (Fin n)) : quadForm c₀ c Q x = qv c₀ c (upper Q) (vec x) := by
  have hU : ∀ j, (upper Q *ᵥ vec x) j = ∑ k ∈ x, if j < k then Q j k else 0 := fun j => by
    show (fun k => upper Q j k) ⬝ᵥ vec x = _
    rw [dotProduct_vec]
    rfl
  rw [qv, dotProduct_vec, dotProduct_comm, dotProduct_vec, quadForm, linForm, linForm]
  simp only [hU]

/-- The diagonal matrix erasing coordinate `i`. -/
def eraseMat (i : Fin n) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  diagonal fun j => if j = i then 0 else 1

/-- Erasing coordinate `i` of an indicator vector. -/
theorem eraseMat_mulVec_vec (i : Fin n) (x : Finset (Fin n)) :
    eraseMat i *ᵥ vec x = vec (x.erase i) := by
  funext j
  rw [eraseMat, mulVec_diagonal]
  by_cases hj : j = i
  · simp [vec, hj]
  · simp [vec, hj, mem_erase]

/-- `(-1)^{f}` summed over the cube counts where `f = 1`. -/
theorem sum_sgn_eq (f : Finset (Fin n) → ZMod 2) :
    ∑ x, sgn (f x) = 2 ^ n - 2 * ((univ.filter fun x => f x = 1).card : ℤ) := by
  have h : ∀ x, sgn (f x) = 1 - 2 * (if f x = 1 then 1 else 0) := by
    intro x
    rcases zmod2_cases (f x) with h | h <;> simp [sgn, h]
  simp only [h, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ,
    Fintype.card_finset, Fintype.card_fin]
  ring

/-- **Quadratic bias lemma.** A quadratic direction `i` of a subgraph of `Q_n` retaining at least
`(1/2 + η) 2^{n-1}` edges is a Boolean function of `d + 1` linear forms, where `2^d (2η)^2 ≤ 1`. -/
theorem exists_dirFun_of_quadratic {G : Finset (Fin n × Finset (Fin n))} (hGc : G ⊆ cubeEdges n)
    {i : Fin n} (hq : DirQuadratic G i) {η : ℝ} (hη : 0 < η)
    (hdense : (1 / 2 + η) * 2 ^ (n - 1) ≤
      ((univ.filter fun x : Finset (Fin n) => (i, x) ∈ G).card : ℝ)) :
    ∃ d : ℕ, (2 : ℝ) ^ d * (2 * η) ^ 2 ≤ 1 ∧ DirFunOfLinearForms G (d + 1) i := by
  obtain ⟨c₀, c, Q, hQ⟩ := hq
  set q : (Fin n → ZMod 2) → ZMod 2 := fun v => qv c₀ c (upper Q) (eraseMat i *ᵥ v) with hqdef
  set M := (eraseMat i)ᵀ * (upper Q + (upper Q)ᵀ) * eraseMat i with hM
  have hpol : IsPolar q M := (isPolar_qv c₀ c (upper Q)).comp (eraseMat i)
  have hqx : ∀ x, q (vec x) = quadForm c₀ c Q (x.erase i) := fun x => by
    simp only [hqdef, eraseMat_mulVec_vec, quadForm_eq]
  -- The bias of `q` is `2^n - 4 dirCount`.
  have hcount : (univ.filter fun x : Finset (Fin n) => quadForm c₀ c Q (x.erase i) = 1).card =
      2 * (univ.filter fun x : Finset (Fin n) => (i, x) ∈ G).card := by
    rw [card_filter_eq_two_mul_of_flip (k := i) _ fun x => by rw [erase_flipCoord]]
    congr 2
    ext x
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hx, h⟩
      rw [erase_eq_of_notMem hx] at h
      exact (hQ x hx).2 h
    · intro hx
      have hix : i ∉ x := mem_cubeEdges.1 (hGc hx)
      exact ⟨hix, by rw [erase_eq_of_notMem hix]; exact (hQ x hix).1 hx⟩
  have hsum : ∑ v, sgn (q v) =
      2 ^ n - 4 * ((univ.filter fun x : Finset (Fin n) => (i, x) ∈ G).card : ℤ) := by
    rw [← Fintype.sum_equiv vecEquiv (fun x => sgn (q (vec x))) _ fun x => rfl]
    simp only [hqx]
    rw [sum_sgn_eq, hcount]
    push_cast
    ring
  -- The bias bound.
  set d := Module.finrank (ZMod 2) (LinearMap.range M.mulVecLin) with hd
  have hbias : (∑ v, sgn (q v)) ^ 2 * 2 ^ d ≤ 2 ^ n * 2 ^ n := by
    have h1 := sq_sum_sgn_le hpol
    have h2 : ((univ.filter fun h : Fin n → ZMod 2 => M *ᵥ h = 0).card : ℤ) * 2 ^ d = 2 ^ n := by
      exact_mod_cast card_ker_mul M
    calc (∑ v, sgn (q v)) ^ 2 * 2 ^ d
        ≤ 2 ^ n * (univ.filter fun h : Fin n → ZMod 2 => M *ᵥ h = 0).card * 2 ^ d :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 2 ^ n * 2 ^ n := by rw [mul_assoc, h2]
  refine ⟨d, ?_, ?_⟩
  · -- `Σ (-1)^q ≤ -2η 2^n`, so `(2η)^2 4^n 2^d ≤ 4^n`.
    have hN : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
      rcases Nat.eq_zero_or_pos n with hn | hn
      · exact absurd i.2 (by omega)
      · rw [← pow_succ', Nat.sub_add_cancel hn]
    have hsumR : ((∑ v, sgn (q v) : ℤ) : ℝ) =
        2 ^ n - 4 * ((univ.filter fun x : Finset (Fin n) => (i, x) ∈ G).card : ℝ) := by
      rw [hsum]
      push_cast
      ring
    have hle : ((∑ v, sgn (q v) : ℤ) : ℝ) ≤ -(2 * η * 2 ^ n) := by
      rw [hsumR, hN]
      nlinarith
    have hbiasR : ((∑ v, sgn (q v) : ℤ) : ℝ) ^ 2 * 2 ^ d ≤ 2 ^ n * 2 ^ n := by
      exact_mod_cast hbias
    have hpos : (0 : ℝ) < 2 ^ n * 2 ^ n := by positivity
    have hsq : (2 * η * 2 ^ n) ^ 2 ≤ ((∑ v, sgn (q v) : ℤ) : ℝ) ^ 2 := by
      have h0 : 0 ≤ 2 * η * 2 ^ n := by positivity
      nlinarith
    have hd0 : (0 : ℝ) ≤ 2 ^ d := by positivity
    have : (2 : ℝ) ^ d * (2 * η) ^ 2 * (2 ^ n * 2 ^ n) ≤ 1 * (2 ^ n * 2 ^ n) := by
      nlinarith
    exact le_of_mul_le_mul_right this hpos
  · -- The factorization gives `d + 1` linear forms.
    obtain ⟨l, ℓ, F, hF⟩ := exists_factor hpol
    refine ⟨d + 1, le_rfl, Fin.cons l ℓ, fun w => w 0 + F (Fin.tail w) = 1, fun x hx => ?_⟩
    have h1 : (i, x) ∈ G ↔ q (vec x) = 1 := by
      rw [hqx, erase_eq_of_notMem hx]
      exact hQ x hx
    rw [h1, hF]
    simp only [Fin.cons_zero, Fin.tail_def, Fin.cons_succ, dotProduct_vec]
    exact Iff.rfl

end QuadraticBias

end MathProofs.Erdos86.Barriers
