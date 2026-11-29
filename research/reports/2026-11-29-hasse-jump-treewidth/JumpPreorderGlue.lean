import Mathlib

namespace JumpPreorderGlue

variable {I J Bag : Type*}

def boundedRank (x : ℚ) : ℚ := x/(1+|x|)

theorem boundedRank_bounds (x : ℚ) : -1 < boundedRank x ∧ boundedRank x < 1 := by
  have hp : 0 < 1+|x| := by linarith [abs_nonneg x]
  unfold boundedRank
  rw [lt_div_iff₀ hp, div_lt_iff₀ hp]
  exact ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩

theorem boundedRank_strictMono : StrictMono boundedRank := by
  intro x y hh
  unfold boundedRank
  have hx : 0 < 1+|x| := by linarith [abs_nonneg x]
  have hy : 0 < 1+|y| := by linarith [abs_nonneg y]
  rw [div_lt_div_iff₀ hx hy]
  by_cases hy0 : y < 0
  · rw [abs_of_neg (hh.trans hy0), abs_of_neg hy0]
    linarith
  by_cases hx0 : x < 0
  · have hxn := mul_neg_of_neg_of_pos hx0 hy
    have hyn := mul_nonneg (le_of_not_gt hy0) hx.le
    exact hxn.trans_le hyn
  · rw [abs_of_nonneg (le_of_not_gt hx0), abs_of_nonneg (le_of_not_gt hy0)]
    linarith

variable [Fintype Bag]

noncomputable def below (b : Bag → ℚ) (x : ℚ) : ℕ := by
  classical exact (Finset.univ.filter (fun i => b i < x)).card

def onBag (b : Bag → ℚ) (x : ℚ) : Prop := ∃ i, b i = x

theorem below_mono (b : Bag → ℚ) : Monotone (below b) := by
  intro x y hh
  classical
  unfold below
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.trans_le hh

theorem below_lt_of_hit (b : Bag → ℚ) {x y : ℚ} (hh : x < y) (hx : onBag b x) :
    below b x < below b y := by
  classical
  obtain ⟨i, hi⟩ := hx
  unfold below
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset
    (show (Finset.univ.filter (fun j => b j < x)) ⊆
          (Finset.univ.filter (fun j => b j < y)) by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj.trans hh)).2
  refine ⟨i, ?_, ?_⟩ <;> simp [hi, hh]

/-- Re-parameterize a rational line so its bag values are placed at the
even integers given by the number of strictly lower bag entries. A nonbag
point lies in the immediately preceding open width-two bucket. Repeated bag
labels are counted with multiplicity, consistently on both sides. -/
noncomputable def reparam (b : Bag → ℚ) (x : ℚ) : ℚ := by
  classical
  exact if onBag b x then 2*(below b x : ℚ) else 2*(below b x : ℚ)-1 + boundedRank x

theorem reparam_at_bag (b : Bag → ℚ) (i : Bag) :
    reparam b (b i) = 2*(below b (b i) : ℚ) := by
  classical
  simp [reparam, onBag, show ∃ j, b j = b i from ⟨i,rfl⟩]

theorem reparam_strictMono (b : Bag → ℚ) : StrictMono (reparam b) := by
  classical
  intro x y hxy
  have hmon : (below b x : ℚ) ≤ (below b y : ℚ) := by
    exact_mod_cast below_mono b hxy.le
  have insert (h : below b x < below b y) : (below b x : ℚ)+1 ≤ (below b y : ℚ) := by
    exact_mod_cast h
  have hx := boundedRank_bounds x
  have hy := boundedRank_bounds y
  unfold reparam
  by_cases hxb : onBag b x
  · have hgap := insert (below_lt_of_hit b hxy hxb)
    by_cases hyb : onBag b y <;> simp only [hxb, hyb, ite_true, ite_false] <;> linarith
  · by_cases hyb : onBag b y
    · simp only [hxb, hyb, ite_true, ite_false]
      linarith
    · simp only [hxb, hyb, ite_false]
      linarith [boundedRank_strictMono hxy]

/-- Bag label equality and inequality need not be absolute: shared weak
comparison alone determines all strict lower-counts. -/
theorem reparam_bag_agree (a b : Bag → ℚ)
    (same : ∀ i j, a i ≤ a j ↔ b i ≤ b j) :
    ∀ i, reparam a (a i) = reparam b (b i) := by
  intro i
  rw [reparam_at_bag, reparam_at_bag]
  have heq : below a (a i) = below b (b i) := by
    classical
    unfold below
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simpa only [not_le] using not_congr (same i j)
  rw [heq]

theorem glue_two_witnesses (f : I → ℚ) (g : J → ℚ) (i₀ : Bag → I) (j₀ : Bag → J)
    (same : ∀ u v, f (i₀ u) ≤ f (i₀ v) ↔ g (j₀ u) ≤ g (j₀ v)) :
    ∃ φ ψ : ℚ → ℚ, StrictMono φ ∧ StrictMono ψ ∧
      (∀ u, φ (f (i₀ u)) = ψ (g (j₀ u))) ∧
      (∀ u v, φ (f u) ≤ φ (f v) ↔ f u ≤ f v) ∧
      (∀ u v, ψ (g u) ≤ ψ (g v) ↔ g u ≤ g v) := by
  let a := f ∘ i₀
  let b := g ∘ j₀
  have hφ := reparam_strictMono a
  have hψ := reparam_strictMono b
  exact ⟨reparam a, reparam b, hφ, hψ, reparam_bag_agree a b same,
    fun _ _ => hφ.le_iff_le, fun _ _ => hψ.le_iff_le⟩

/-- Glue concrete label witnesses on sets, taking their precise intersection
as the bag. Cross-side labels may tie, which is harmless: the lemma promises
exactly the comparisons restricted to each input side. -/
theorem glue_union_witness {α : Type*} (A B : Set α) [Fintype ↑(A ∩ B)]
    (f : A → ℚ) (g : B → ℚ)
    (same : ∀ u v : ↑(A ∩ B),
      f ⟨u.1,u.2.1⟩ ≤ f ⟨v.1,v.2.1⟩ ↔ g ⟨u.1,u.2.2⟩ ≤ g ⟨v.1,v.2.2⟩) :
    ∃ h : ↑(A ∪ B) → ℚ, ∃ φ ψ : ℚ → ℚ,
      StrictMono φ ∧ StrictMono ψ ∧
      (∀ u : A, h ⟨u.1,Or.inl u.2⟩ = φ (f u)) ∧
      (∀ u : B, h ⟨u.1,Or.inr u.2⟩ = ψ (g u)) := by
  classical
  obtain ⟨φ,ψ,hφ,hψ,agree,_,_⟩ :=
    glue_two_witnesses f g (fun u : ↑(A ∩ B) => ⟨u.1,u.2.1⟩)
      (fun u : ↑(A ∩ B) => ⟨u.1,u.2.2⟩) same
  let h : ↑(A ∪ B) → ℚ := fun u =>
    if hu : u.1 ∈ A then φ (f ⟨u.1,hu⟩) else ψ (g ⟨u.1,u.2.resolve_left hu⟩)
  refine ⟨h,φ,ψ,hφ,hψ,?_,?_⟩
  · intro u
    simp [h,u.2]
  · intro u
    by_cases hu : u.1 ∈ A
    · simpa only [h, dite_eq_left hu] using (agree ⟨u.1,hu,u.2⟩)
    · simp [h,hu]

#print axioms glue_union_witness
#print axioms boundedRank_strictMono
#print axioms reparam_strictMono
#print axioms glue_two_witnesses

end JumpPreorderGlue
