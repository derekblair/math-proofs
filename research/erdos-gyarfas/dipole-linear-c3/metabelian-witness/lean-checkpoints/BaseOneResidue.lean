import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring

namespace BaseOneResidue

open Function

universe u

variable {R : Type u} [CommRing R]

private theorem nonunit_of_no_right_inverse (x : R) (h : ∀ q, x*q ≠ 1) : ¬ IsUnit x := by
  intro hx
  obtain ⟨v, rfl⟩ := hx
  exact h (↑v⁻¹) v.mul_inv

private theorem choose_maximal (x : R) (hx : ¬ IsUnit x) :
    ∃ J : Ideal R, J.IsMaximal ∧ x ∈ J := by
  have hp : Ideal.span ({x} : Set R) ≠ ⊤ :=
    fun h => hx (Ideal.span_singleton_eq_top.mp h)
  obtain ⟨J, hJ, hle⟩ := Ideal.exists_le_maximal _ hp
  exact ⟨J, hJ, hle (Ideal.subset_span (Set.mem_singleton x))⟩

/-- No proper ideal contains both differences, by the exact unit
relation for the cyclic coefficient action. -/
theorem proper_not_both {t s ra rb : R}
    (hbez : (1-s)*ra + (t-1)*rb = 1) (J : Ideal R) (hJ : J ≠ ⊤)
    (ht : t-1 ∈ J) (hs : s-1 ∈ J) : False := by
  have hm : 1-s ∈ J := by simpa only [neg_sub] using J.neg_mem hs
  have h : (1 : R) ∈ J := by
    rw [← hbez]
    exact J.add_mem (J.mul_mem_right ra hm) (J.mul_mem_right rb ht)
  exact hJ (J.eq_top_iff_one.mpr h)

private theorem not_first_third {t s ra rb : R}
    (hbez : (1-s)*ra + (t-1)*rb = 1) (J : Ideal R) (hJ : J ≠ ⊤)
    (ht : t-1 ∈ J) (hd : t-s ∈ J) : False := by
  have h : s-1 ∈ J := by
    simpa only [sub_sub_sub_cancel_left] using J.sub_mem ht hd
  exact proper_not_both hbez J hJ ht h

private theorem not_second_third {t s ra rb : R}
    (hbez : (1-s)*ra + (t-1)*rb = 1) (J : Ideal R) (hJ : J ≠ ⊤)
    (hs : s-1 ∈ J) (hd : t-s ∈ J) : False := by
  have h : t-1 ∈ J := by
    simpa only [sub_add_sub_cancel] using J.add_mem hd hs
  exact proper_not_both hbez J hJ h hs

/-- The three distinct ideals of the coefficient ring, in exactly
the order used by the affine scalar-core argument. -/
structure ThreeResidues (t s : R) where
  ideal : Fin 3 → Ideal R
  maximal : ∀ i, (ideal i).IsMaximal
  first_mem : t-1 ∈ ideal 0
  second_mem : s-1 ∈ ideal 1
  diagonal_mem : t-s ∈ ideal 2
  pairwise_ne : Pairwise (fun i j => ideal i ≠ ideal j)

theorem three_residues_exist (t s ra rb : R)
    (ht : ∀ q, (t-1)*q ≠ 1) (hs : ∀ q, (s-1)*q ≠ 1)
    (hd : ∀ q, (t-s)*q ≠ 1)
    (hbez : (1-s)*ra + (t-1)*rb = 1) :
    Nonempty (ThreeResidues t s) := by
  obtain ⟨m₀, h₀, e₀⟩ := choose_maximal _ (nonunit_of_no_right_inverse _ ht)
  obtain ⟨m₁, h₁, e₁⟩ := choose_maximal _ (nonunit_of_no_right_inverse _ hs)
  obtain ⟨m₂, h₂, e₂⟩ := choose_maximal _ (nonunit_of_no_right_inverse _ hd)
  have n01 : m₀ ≠ m₁ := fun e =>
    proper_not_both hbez m₀ h₀.ne_top e₀ (e.symm ▸ e₁)
  have n02 : m₀ ≠ m₂ := fun e =>
    not_first_third hbez m₀ h₀.ne_top e₀ (e.symm ▸ e₂)
  have n12 : m₁ ≠ m₂ := fun e =>
    not_second_third hbez m₁ h₁.ne_top e₁ (e.symm ▸ e₂)
  let fn : Fin 3 → Ideal R := ![m₀, m₁, m₂]
  have hmax : ∀ i, (fn i).IsMaximal := by
    intro i
    fin_cases i <;> first | exact h₀ | exact h₁ | exact h₂
  have hn : Pairwise (fun i j => fn i ≠ fn j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact False.elim (hij rfl)
            | exact n01 | exact n02 | exact n12
            | exact n01.symm | exact n02.symm | exact n12.symm
  exact ⟨⟨fn,hmax,e₀,e₁,e₂,hn⟩⟩

namespace ThreeResidues

variable {t s : R} (D : ThreeResidues t s)

theorem coprime : Pairwise (IsCoprime on D.ideal) := by
  intro i j hij
  letI : (D.ideal i).IsMaximal := D.maximal i
  letI : (D.ideal j).IsMaximal := D.maximal j
  exact Ideal.isCoprime_of_isMaximal (D.pairwise_ne hij)

/-- An actual Mathlib field, not an abstract type with assumed scalar
properties. -/
noncomputable def residueField (i : Fin 3) : Field (R ⧸ D.ideal i) := by
  letI : (D.ideal i).IsMaximal := D.maximal i
  exact Ideal.Quotient.field (D.ideal i)

def reduce (i : Fin 3) : R →+* (R ⧸ D.ideal i) := Ideal.Quotient.mk (D.ideal i)

/-- The canonical residue map is jointly onto by Mathlib's ring CRT. -/
theorem jointly_surjective :
    Function.Surjective (fun x : R => fun i : Fin 3 => D.reduce i x) := by
  intro z
  obtain ⟨x,hx⟩ := Ideal.pi_quotient_surjective D.coprime z
  exact ⟨x,funext hx⟩

theorem first_t_one : D.reduce 0 t = 1 := by
  have h : D.reduce 0 (t-1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr D.first_mem
  exact sub_eq_zero.mp (by simpa only [map_sub,map_one] using h)

theorem second_s_one : D.reduce 1 s = 1 := by
  have h : D.reduce 1 (s-1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr D.second_mem
  exact sub_eq_zero.mp (by simpa only [map_sub,map_one] using h)

theorem diagonal_equal : D.reduce 2 t = D.reduce 2 s := by
  have h : D.reduce 2 (t-s) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr D.diagonal_mem
  exact sub_eq_zero.mp (by simpa only [map_sub] using h)

theorem not_both_one (i : Fin 3) {ra rb : R}
    (hbez : (1-s)*ra + (t-1)*rb = 1)
    (ht : D.reduce i t = 1) (hs : D.reduce i s = 1) : False := by
  letI := D.residueField i
  have h := congrArg (D.reduce i) hbez
  have hz : (0 : R ⧸ D.ideal i) = 1 := by
    simpa only [map_mul,map_add,map_sub,map_one,ht,hs,sub_self,zero_mul,add_zero] using h
  exact zero_ne_one hz

theorem unit_nonzero (i : Fin 3) {a : R} (ha : IsUnit a) :
    D.reduce i a ≠ 0 := by
  letI := D.residueField i
  exact (ha.map (D.reduce i)).ne_zero

/-- The actual quotient scalar table:
(1,lambda), (mu,1), (nu,nu), with lambda, mu, nu nonzero and not one. -/
theorem scalar_table {ra rb : R} (hbez : (1-s)*ra + (t-1)*rb = 1)
    (ht : IsUnit t) (hs : IsUnit s) :
    (D.reduce 0 t = 1 ∧ D.reduce 0 s ≠ 0 ∧ D.reduce 0 s ≠ 1) ∧
    (D.reduce 1 s = 1 ∧ D.reduce 1 t ≠ 0 ∧ D.reduce 1 t ≠ 1) ∧
    (D.reduce 2 t = D.reduce 2 s ∧ D.reduce 2 t ≠ 0 ∧ D.reduce 2 t ≠ 1) :=
  ⟨⟨D.first_t_one,D.unit_nonzero 0 hs,fun h => D.not_both_one 0 hbez D.first_t_one h⟩,
   ⟨⟨D.second_s_one,D.unit_nonzero 1 ht,fun h => D.not_both_one 1 hbez h D.second_s_one⟩,
    ⟨D.diagonal_equal,D.unit_nonzero 2 ht,
      fun h => D.not_both_one 2 hbez h (D.diagonal_equal.symm.trans h)⟩⟩⟩

end ThreeResidues

#print axioms three_residues_exist
#print axioms ThreeResidues.residueField
#print axioms ThreeResidues.jointly_surjective
#print axioms ThreeResidues.scalar_table

end BaseOneResidue

namespace BaseOneResidue

universe u

namespace ThreeResidues

variable {R : Type u} [CommRing R] {t s : R} (D : ThreeResidues t s)

theorem residue_finite [Finite R] (i : Fin 3) : Finite (R ⧸ D.ideal i) :=
  Finite.of_surjective _ (Ideal.Quotient.mk_surjective (I := D.ideal i))

theorem card_dvd (i : Fin 3) : Nat.card (R ⧸ D.ideal i) ∣ Nat.card R := by
  change (D.ideal i).toAddSubgroup.index ∣ Nat.card R
  exact (D.ideal i).toAddSubgroup.index_dvd_card

theorem residue_odd (ho : Odd (Nat.card R)) (i : Fin 3) :
    Odd (Nat.card (R ⧸ D.ideal i)) :=
  Odd.of_dvd_nat ho (D.card_dvd i)

end ThreeResidues

/-- Affine conjugacy on a field coordinate, with constant shifts
specified explicitly and the original linear scalars unchanged. -/
structure NormalizedPair {K : Type u} [Ring K] (t s a b a' b' : K) where
  chart : K ≃ K
  left : ∀ x, chart (t*x+a) = t * chart x+a'
  right : ∀ x, chart (s*x+b) = s * chart x+b'

section FieldChart

variable {K : Type u} [Field K]

def fieldChart (k z : K) (h : k ≠ 0) : K ≃ K where
  toFun x := k*(x-z)
  invFun y := k⁻¹*y+z
  left_inv x := by
    change k⁻¹*(k*(x-z))+z=x
    rw [← mul_assoc, inv_mul_cancel₀ h, one_mul, sub_add_cancel]
  right_inv y := by
    change k*((k⁻¹*y+z)-z)=y
    rw [add_sub_cancel_right, ← mul_assoc, mul_inv_cancel₀ h, one_mul]

theorem conjugation_formula (k z t a x : K) (hk : k ≠ 0) :
    fieldChart k z hk (t*x+a) = t*fieldChart k z hk x + k*((t-1)*z+a) := by
  change k*(t*x+a-z) = t*(k*(x-z))+k*((t-1)*z+a)
  ring

def normalize_at (t s a b a' b' k z : K) (hk : k ≠ 0)
    (hα : k*((t-1)*z+a)=a') (hβ : k*((s-1)*z+b)=b') :
    NormalizedPair t s a b a' b' :=
  ⟨fieldChart k z hk,
    fun x => (conjugation_formula k z t a x hk).trans (congrArg (_+·) hα),
    fun x => (conjugation_formula k z s b x hk).trans (congrArg (_+·) hβ)⟩

theorem centered_shift (q b : K) (hq : q ≠ 1) :
    (q-1)*((1-q)⁻¹*b)+b=0 := by
  have hn : 1-q ≠ 0 := sub_ne_zero.mpr hq.symm
  have eq : (1-q)*((1-q)⁻¹*b)=b := by
    rw [← mul_assoc,mul_inv_cancel₀ hn,one_mul]
  calc (q-1)*((1-q)⁻¹*b)+b = -((1-q)*((1-q)⁻¹*b))+b := by ring
    _ = 0 := by rw [eq,neg_add_cancel]

theorem first_char_normalizes (s a b : K) (hs : s ≠ 1)
    (h : (1-s)*a + (1-1)*b=1) :
    Nonempty (NormalizedPair 1 s a b 1 0) := by
  have ea : (1-s)*a=1 := by simpa only [sub_self,zero_mul,add_zero] using h
  have ha : a ≠ 0 := by
    intro e
    have e' : (0 : K)=1 := by simpa only [e,mul_zero] using ea
    exact zero_ne_one e'
  refine ⟨normalize_at _ _ _ _ _ _ a⁻¹ ((1-s)⁻¹*b) (inv_ne_zero ha) ?_ ?_⟩
  · rw [sub_self,zero_mul,zero_add,inv_mul_cancel₀ ha]
  · rw [centered_shift s b hs,mul_zero]

theorem second_char_normalizes (t a b : K) (ht : t ≠ 1)
    (h : (1-1)*a + (t-1)*b=1) :
    Nonempty (NormalizedPair t 1 a b 0 1) := by
  have eb : (t-1)*b=1 := by simpa only [sub_self,zero_mul,zero_add] using h
  have hb : b ≠ 0 := by
    intro e
    have e' : (0 : K)=1 := by simpa only [e,mul_zero] using eb
    exact zero_ne_one e'
  refine ⟨normalize_at _ _ _ _ _ _ b⁻¹ ((1-t)⁻¹*a) (inv_ne_zero hb) ?_ ?_⟩
  · rw [centered_shift t a ht,mul_zero]
  · rw [sub_self,zero_mul,zero_add,inv_mul_cancel₀ hb]

theorem diagonal_char_normalizes (t a b : K) (ht : t ≠ 1)
    (h : (1-t)*a + (t-1)*b=1) :
    Nonempty (NormalizedPair t t a b 1 0) := by
  have ed : (1-t)*(a-b)=1 := by
    calc (1-t)*(a-b) = (1-t)*a+(t-1)*b := by ring
      _ = 1 := h
  have hd : a-b ≠ 0 := by
    intro e
    have e' : (0 : K)=1 := by simpa only [e,mul_zero] using ed
    exact zero_ne_one e'
  let z := (1-t)⁻¹*b
  have hb : (t-1)*z+b=0 := centered_shift t b ht
  have hshift : (t-1)*z+a=a-b := by
    have hh : (t-1)*z= -b := eq_neg_of_add_eq_zero_left hb
    rw [hh,sub_eq_add_neg,add_comm]
  refine ⟨normalize_at _ _ _ _ _ _ (a-b)⁻¹ z (inv_ne_zero hd) ?_ ?_⟩
  · rw [hshift,inv_mul_cancel₀ hd]
  · rw [hb,mul_zero]

end FieldChart

namespace ThreeResidues

variable {R : Type u} [CommRing R] {t s : R} (D : ThreeResidues t s)

private theorem reduce_relation (i : Fin 3) {a b : R}
    (h : (1-s)*a+(t-1)*b=1) :
    (1-D.reduce i s)*D.reduce i a+(D.reduce i t-1)*D.reduce i b=1 := by
  simpa only [map_add,map_sub,map_mul,map_one] using congrArg (D.reduce i) h

/-- Actual affine equivalences put the three residue-coordinate
pairs in the published normalized scalar forms. -/
theorem normalize_three {a b : R} (h : (1-s)*a+(t-1)*b=1) :
    Nonempty (NormalizedPair 1 (D.reduce 0 s) (D.reduce 0 a) (D.reduce 0 b) 1 0) ∧
    Nonempty (NormalizedPair (D.reduce 1 t) 1 (D.reduce 1 a) (D.reduce 1 b) 0 1) ∧
    Nonempty (NormalizedPair (D.reduce 2 t) (D.reduce 2 t) (D.reduce 2 a) (D.reduce 2 b) 1 0) := by
  refine ⟨?_,?_,?_⟩
  · letI := D.residueField 0
    exact first_char_normalizes _ _ _
      (fun hs => D.not_both_one 0 h D.first_t_one hs)
      (by simpa only [D.first_t_one] using D.reduce_relation 0 h)
  · letI := D.residueField 1
    exact second_char_normalizes _ _ _
      (fun ht => D.not_both_one 1 h ht D.second_s_one)
      (by simpa only [D.second_s_one] using D.reduce_relation 1 h)
  · letI := D.residueField 2
    exact diagonal_char_normalizes _ _ _
      (fun ht => D.not_both_one 2 h ht (D.diagonal_equal.symm.trans ht))
      (by simpa only [← D.diagonal_equal] using D.reduce_relation 2 h)

end ThreeResidues

#print axioms ThreeResidues.card_dvd
#print axioms ThreeResidues.residue_odd
#print axioms ThreeResidues.normalize_three

end BaseOneResidue

namespace BaseOneResidue.ThreeResidues

universe u
variable {R : Type u} [CommRing R] {t s : R}
variable (D : ThreeResidues t s)

abbrev Product :=
  (R ⧸ D.ideal 0) × (R ⧸ D.ideal 1) × (R ⧸ D.ideal 2)

private def asFamily (z : D.Product) : (i : Fin 3) → R ⧸ D.ideal i :=
  Fin.cases z.1 (Fin.cases z.2.1 (Fin.cases z.2.2 (fun i : Fin 0 => i.elim0)))

/-- Simultaneously normalized quotient of the coefficient affine
pair, with exactly the scalar-coordinate conventions used by the tapes. -/
structure ProductCore (a b : R) where
  project : R → D.Product
  surjective : Function.Surjective project
  left : ∀ r, project (t*r+a) =
    ((project r).1+1, D.reduce 1 t*(project r).2.1, D.reduce 2 t*(project r).2.2+1)
  right : ∀ r, project (s*r+b) =
    (D.reduce 0 s*(project r).1, (project r).2.1+1, D.reduce 2 t*(project r).2.2)

theorem normalized_product_core {a b : R} (h : (1-s)*a+(t-1)*b=1) :
    Nonempty (D.ProductCore a b) := by
  obtain ⟨⟨n₀⟩,⟨n₁⟩,⟨n₂⟩⟩ := D.normalize_three h
  let p : R → D.Product := fun r =>
    (n₀.chart (D.reduce 0 r), n₁.chart (D.reduce 1 r), n₂.chart (D.reduce 2 r))
  refine ⟨⟨p,?_ ,?_ ,?_⟩⟩
  · intro y
    let w : D.Product := (n₀.chart.symm y.1, n₁.chart.symm y.2.1, n₂.chart.symm y.2.2)
    obtain ⟨r,hr⟩ := D.jointly_surjective (D.asFamily w)
    have h₀ : D.reduce 0 r = n₀.chart.symm y.1 := congrFun hr 0
    have h₁ : D.reduce 1 r = n₁.chart.symm y.2.1 := congrFun hr 1
    have h₂ : D.reduce 2 r = n₂.chart.symm y.2.2 := congrFun hr 2
    exact ⟨r,Prod.ext
      ((congrArg n₀.chart h₀).trans (n₀.chart.apply_symm_apply _))
      (Prod.ext ((congrArg n₁.chart h₁).trans (n₁.chart.apply_symm_apply _))
        ((congrArg n₂.chart h₂).trans (n₂.chart.apply_symm_apply _)))⟩
  · intro r
    have h₀ : n₀.chart (D.reduce 0 (t*r+a))=n₀.chart (D.reduce 0 r)+1 := by
      simpa only [map_add,map_mul,D.first_t_one,one_mul] using n₀.left (D.reduce 0 r)
    have h₁ : n₁.chart (D.reduce 1 (t*r+a))=D.reduce 1 t*n₁.chart (D.reduce 1 r) := by
      simpa only [map_add,map_mul,add_zero] using n₁.left (D.reduce 1 r)
    have h₂ : n₂.chart (D.reduce 2 (t*r+a))=D.reduce 2 t*n₂.chart (D.reduce 2 r)+1 := by
      simpa only [map_add,map_mul] using n₂.left (D.reduce 2 r)
    exact Prod.ext h₀ (Prod.ext h₁ h₂)
  · intro r
    have h₀ : n₀.chart (D.reduce 0 (s*r+b))=D.reduce 0 s*n₀.chart (D.reduce 0 r) := by
      simpa only [map_add,map_mul,add_zero] using n₀.right (D.reduce 0 r)
    have h₁ : n₁.chart (D.reduce 1 (s*r+b))=n₁.chart (D.reduce 1 r)+1 := by
      simpa only [map_add,map_mul,D.second_s_one,one_mul] using n₁.right (D.reduce 1 r)
    have h₂ : n₂.chart (D.reduce 2 (s*r+b))=D.reduce 2 t*n₂.chart (D.reduce 2 r) := by
      simpa only [map_add,map_mul,← D.diagonal_equal,add_zero] using n₂.right (D.reduce 2 r)
    exact Prod.ext h₀ (Prod.ext h₁ h₂)

#print axioms normalized_product_core

end BaseOneResidue.ThreeResidues
