import CoMoMSectorMatrix

open scoped BigOperators
set_option linter.unusedSectionVars false

namespace CoMoMLocalSupport

open CoMoMDuality CoMoMContraction CoMoMSectorMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def expand (T : Finset ι) (a : T → ℕ) (i : ι) : ℕ :=
  if hi : i ∈ T then a ⟨i,hi⟩ else 0

def crop (T : Finset ι) (a : ι → ℕ) (i : T) : ℕ := a i

@[simp] theorem expand_mem (T : Finset ι) (a : T → ℕ) (i : T) :
    expand T a i = a i := by simp [expand, i.property]

@[simp] theorem expand_notMem (T : Finset ι) (a : T → ℕ) {i : ι} (hi : i ∉ T) :
    expand T a i = 0 := by simp [expand, hi]

theorem expandSupp (T : Finset ι) (a : T → ℕ) : supp (expand T a) ⊆ T := by
  intro i hi
  by_contra hn
  simp [supp, hn] at hi

theorem expandCrop (T : Finset ι) (a : ι → ℕ) (ha : supp a ⊆ T) :
    expand T (crop T a) = a := by
  ext i
  by_cases hi : i ∈ T
  · simp [expand, crop, hi]
  · have hz : a i = 0 := by
      by_contra hn
      exact hi (ha (by simp [supp, hn]))
    simp [expand, hi, hz]

theorem expandLe (T : Finset ι) (a b : T → ℕ) :
    expand T a ≤ expand T b ↔ a ≤ b := by
  constructor
  · intro h i
    simpa using h i
  · intro h i
    by_cases hi : i ∈ T
    · simpa [expand, hi] using h ⟨i,hi⟩
    · simp [expand, hi]

theorem expandSub (T : Finset ι) (a b : T → ℕ) :
    expand T a - expand T b = expand T (a-b) := by
  ext i
  by_cases hi : i ∈ T <;> simp [expand, hi]

theorem expandProd (T : Finset ι) {R : Type*} [CommMonoid R] (g : ι → R)
    (h : ∀ i ∉ T, g i = 1) : (∏ i, g i) = ∏ i : T, g i := by
  rw [← Finset.prod_subset T.subset_univ (by intro i _ hi; exact h i hi)]
  exact Finset.prod_subtype T (fun _ => Iff.rfl) g

theorem expandDeg (T : Finset ι) (a : T → ℕ) : deg (expand T a) = deg a := by
  unfold deg
  calc
    (∑ i, expand T a i) = ∑ i ∈ T, expand T a i := by
      symm
      exact Finset.sum_subset T.subset_univ (by intro i _ hi; exact expand_notMem T a hi)
    _ = ∑ i : T, expand T a i := (Finset.sum_coe_sort T (expand T a)).symm
    _ = _ := by simp

theorem expandWeight (T : Finset ι) (a : T → ℕ) : weight (expand T a) = weight a := by
  unfold weight
  rw [expandProd T _ (by intro i hi; simp [hi])]
  simp

theorem expandChoose (T : Finset ι) (a b : T → ℕ) :
    chooseProd (expand T a) (expand T b) = chooseProd a b := by
  unfold chooseProd
  rw [expandProd T _ (by intro i hi; simp [hi])]
  simp

theorem expandDProd (T : Finset ι) (D : ι → ℚ) (a : T → ℕ) :
    (∏ i, D i ^ expand T a i) = ∏ i : T, D i ^ a i := by
  rw [expandProd T _ (by intro i hi; simp [hi])]
  simp

theorem expandShift (T : Finset ι) (D : ι → ℚ) (a b : T → ℕ) (j : ℕ) :
    shiftCoeff D (expand T a) (expand T b) j =
      shiftCoeff (fun i : T => D i) a b j := by
  classical
  have hh : (fun i => expand T a i - expand T b i) = expand T (a-b) :=
    expandSub T a b
  have hd : (∑ i, expand T (a-b) i) = ∑ i : T, (a-b) i := expandDeg T (a-b)
  unfold shiftCoeff
  have hp : (∏ i, D i ^ (expand T a i - expand T b i)) = ∏ i : T, D i ^ (a i-b i) := by
    change (∏ i, D i ^ (expand T a - expand T b) i) = ∏ i : T, D i ^ (a-b) i
    rw [expandSub, expandDProd]
  simp only [hh, hd, hp, expandLe, expandChoose]
  rfl

/-- Extend by zero identifies fixed-degree local monomials with the
full-coordinate terminals whose support is contained in T. -/
def localTerminals (T : Finset ι) (p : ℕ) :
    {a : T → ℕ // deg a = p} ≃ {b : ι → ℕ // b ∈ layer T p} where
  toFun a := ⟨expand T a.1, (memLayer _ _ _).mpr
    ⟨(expandDeg T _).trans a.2, expandSupp T _⟩⟩
  invFun b := ⟨crop T b.1, by
    have hb := (memLayer _ _ _).mp b.2
    rw [← expandDeg T (crop T b.1), expandCrop T _ hb.2, hb.1]⟩
  left_inv a := by ext i; exact expand_mem T a.1 i
  right_inv b := by
    apply Subtype.ext
    exact expandCrop T b.1 ((memLayer _ _ _).mp b.2).2

theorem sumExpand (T : Finset ι) (p : ℕ) (g : (ι → ℕ) → ℚ) :
    (∑ b ∈ layer (Finset.univ : Finset T) p, g (expand T b)) =
      ∑ b ∈ layer T p, g b := by
  classical
  apply Finset.sum_bij (fun (b : T → ℕ) _ => expand T b)
  · intro b hb
    have hd := ((memLayer _ _ _).mp hb).1
    exact (memLayer _ _ _).mpr ⟨(expandDeg T _).trans hd, expandSupp T _⟩
  · intro b hb c hc he
    ext i
    simpa using congrFun he i
  · intro b hb
    have hh := (memLayer _ _ _).mp hb
    have he := expandCrop T b hh.2
    refine ⟨crop T b, (memLayer _ _ _).mpr ⟨?_, Finset.subset_univ _⟩, he⟩
    rw [← expandDeg T (crop T b), he, hh.1]
  · intro b hb
    rfl

/-- The zero-row identity on genuinely local coordinates. -/
theorem localSectorShiftRow {κ : Type*} [Fintype κ]
    (D : κ → ι → ℚ) (m : κ → ℚ) (f : κ → State ι) (M : ℕ)
    (ce : ∀ k a, deg a < M → f k a = ∑ r, D k r * f k (a + e r))
    (pc : ∀ a r, deg a < M → (∑ k, m k * D k r * f k (a + e r)) = 0)
    (T : Finset ι) (hT : T.card ≤ M)
    (a : T → ℕ) (j : ℕ) (h : deg a + j = M-T.card)
    (vanish : ∀ k b, deg b = M → T ⊂ supp b → f k b = 0)
    (r : T) :
    (∑ k, m k * D k r *
      (∑ b ∈ layer (Finset.univ : Finset T) (M-T.card),
        shiftCoeff (fun i : T => D k i) b a j *
          (f k (ones T+expand T b) / (weight b : ℚ)))) = 0 := by
  have hp := anySectorShiftRow D m f M ce pc T hT (expand T a)
    (expandSupp T a) j (by rwa [expandDeg]) vanish r r.property
  calc
    _ = ∑ k, m k * D k r *
      (∑ b ∈ layer T (M-T.card),
        shiftCoeff (D k) b (expand T a) j *
          (f k (ones T+b) / (weight b : ℚ))) := by
      apply Finset.sum_congr rfl
      intro k hk
      congr 1
      rw [← sumExpand T]
      simp only [expandShift, expandWeight]
    _ = 0 := hp

end CoMoMLocalSupport

#print axioms CoMoMLocalSupport.expandShift
#print axioms CoMoMLocalSupport.localTerminals

#print axioms CoMoMLocalSupport.sumExpand
#print axioms CoMoMLocalSupport.localSectorShiftRow
