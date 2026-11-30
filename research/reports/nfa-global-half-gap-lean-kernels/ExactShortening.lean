import LengthPeriod
import WordRuns

namespace GlobalGapShortening

open GlobalGapWords GlobalGapMatrix GlobalGapPeriod
open scoped BigOperators

/-- Boolean transition relations, realized as finite sets of ordered pairs.
Multiplication is relational composition, not Boolean-ring matrix multiplication. -/
structure Support (Q : Type*) where
  edges : Finset (Q × Q)
  deriving DecidableEq

namespace Support

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

instance : Fintype (Support Q) :=
  Fintype.ofEquiv (Finset (Q × Q)) ⟨Support.mk, Support.edges, fun _ => rfl,
    fun ⟨_⟩ => rfl⟩

private def ident : Support Q :=
  ⟨Finset.univ.filter fun ij => ij.1 = ij.2⟩

/-- Compose two successive allowed boundary relations. -/
private def compose (A B : Support Q) : Support Q :=
  ⟨Finset.univ.filter fun ik => ∃ j : Q, (ik.1,j) ∈ A.edges ∧ (j,ik.2) ∈ B.edges⟩

@[simp] private theorem mem_ident (i j : Q) :
    (i,j) ∈ (ident : Support Q).edges ↔ i = j := by
  simp [ident]

@[simp] private theorem mem_compose (A B : Support Q) (i k : Q) :
    (i,k) ∈ (compose A B).edges ↔ ∃ j : Q, (i,j) ∈ A.edges ∧ (j,k) ∈ B.edges := by
  simp [compose]

omit [Fintype Q] [DecidableEq Q] in
private theorem ext_pairs {A B : Support Q}
    (h : ∀ i j, (i,j) ∈ A.edges ↔ (i,j) ∈ B.edges) : A = B := by
  cases A
  cases B
  congr 1
  ext ⟨i,j⟩
  exact h i j

instance : Monoid (Support Q) where
  one := ident
  mul := compose
  one_mul A := by
    apply ext_pairs
    intro i k
    change (i,k) ∈ (compose ident A).edges ↔ _
    simp
  mul_one A := by
    apply ext_pairs
    intro i k
    change (i,k) ∈ (compose A ident).edges ↔ _
    simp
  mul_assoc A B C := by
    apply ext_pairs
    intro i k
    change (i,k) ∈ (compose (compose A B) C).edges ↔
      (i,k) ∈ (compose A (compose B C)).edges
    simp only [mem_compose]
    constructor
    · rintro ⟨j, ⟨h,hA,hB⟩,hC⟩
      exact ⟨h,hA,j,hB,hC⟩
    · rintro ⟨h,hA,j,hB,hC⟩
      exact ⟨j,⟨h,hA,hB⟩,hC⟩

@[simp] theorem mem_one (i j : Q) :
    (i,j) ∈ (1 : Support Q).edges ↔ i = j :=
  mem_ident i j

@[simp] theorem mem_mul (A B : Support Q) (i k : Q) :
    (i,k) ∈ (A*B).edges ↔ ∃ j : Q, (i,j) ∈ A.edges ∧ (j,k) ∈ B.edges :=
  mem_compose A B i k

/-- Positive support respects natural-matrix multiplication and identity. -/
def ofMatrix : Matrix Q Q ℕ →* Support Q where
  toFun A := ⟨Finset.univ.filter fun ij => 0 < A ij.1 ij.2⟩
  map_one' := by
    apply ext_pairs
    intro i j
    change (i,j) ∈ (Finset.univ.filter fun ij : Q × Q => 0 < (1 : Matrix Q Q ℕ) ij.1 ij.2) ↔
      (i,j) ∈ (ident : Support Q).edges
    rw [Finset.mem_filter, mem_ident]
    simp only [Finset.mem_univ, true_and, Matrix.one_apply]
    split <;> simp_all
  map_mul' A B := by
    apply ext_pairs
    intro i k
    change (i,k) ∈ (Finset.univ.filter fun ij : Q × Q => 0 < (A*B) ij.1 ij.2) ↔
      (i,k) ∈ (compose (⟨Finset.univ.filter fun ij => 0 < A ij.1 ij.2⟩ : Support Q)
        ⟨Finset.univ.filter fun ij => 0 < B ij.1 ij.2⟩).edges
    simpa only [mem_compose, Finset.mem_filter, Finset.mem_univ, true_and] using
      GlobalGapMatrix.support_multiplication A B i k

@[simp] theorem mem_ofMatrix (A : Matrix Q Q ℕ) (i j : Q) :
    (i,j) ∈ (ofMatrix A).edges ↔ 0 < A i j := by
  simp [ofMatrix]

theorem same_ofMatrix {A B : Matrix Q Q ℕ} (h : ofMatrix A = ofMatrix B) (i j : Q) :
    0 < A i j ↔ 0 < B i j := by
  rw [← mem_ofMatrix, h, mem_ofMatrix]

end Support

section Words
variable {Q Alphabet : Type*} [Fintype Q] [DecidableEq Q]
  (A : Alphabet → Matrix Q Q ℕ)

private theorem lift_image_list {M : Type*} (f : Alphabet → M)
    (l : List M) (h : ∀ b ∈ l, ∃ a, f a = b) :
    ∃ w : List Alphabet, w.map f = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons b l ih =>
    obtain ⟨a,rfl⟩ := h b (List.mem_cons_self)
    obtain ⟨w,hw⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact ⟨a::w, by simp [hw]⟩

theorem support_word (w : List Alphabet) :
    Support.ofMatrix (word A w) =
      (w.map (fun a => Support.ofMatrix (A a))).prod := by
  simp [word, map_list_prod, List.map_map, Function.comp_def]

variable [Fintype Alphabet]

/-- Endpoint support classes of words of the same sufficiently late residue
coincide, uniformly across all starting and ending states. -/
theorem eventual_support_period :
    ∃ l p : ℕ, 0 < p ∧ ∀ a b : ℕ, l ≤ a → l ≤ b → a ≡ b [MOD p] →
      ∀ w : List Alphabet, w.length = a → ∃ v : List Alphabet, v.length = b ∧
        Support.ofMatrix (word A v) = Support.ofMatrix (word A w) := by
  let f : Alphabet → Support Q := fun a => Support.ofMatrix (A a)
  let letters := Finset.univ.image f
  obtain ⟨l,p,hp,h⟩ := reach_eventual_period letters
  refine ⟨l,p,hp,?_⟩
  intro a b ha hb hab w hw
  have hm : Support.ofMatrix (word A w) ∈ reach letters a := by
    apply (reach_iff letters a _).2
    refine ⟨w.map f, by simpa, ?_, (support_word A w).symm⟩
    intro m hm
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hm
    exact Finset.mem_image_of_mem f (Finset.mem_univ x)
  rw [h a b ha hb hab] at hm
  obtain ⟨l',hl',hl'letters,hl'prod⟩ := (reach_iff letters b _).1 hm
  obtain ⟨v,hv⟩ := lift_image_list f l' (fun m hm => by
    obtain ⟨x,_,hx⟩ := Finset.mem_image.mp (hl'letters m hm)
    exact ⟨x,hx⟩)
  refine ⟨v, ?_, ?_⟩
  · simpa using (congrArg List.length hv).trans hl'
  · rw [support_word, ← hl'prod]
    exact congrArg List.prod hv

/-- For any fixed length all natural matrix entries have one common bound. -/
theorem exists_uniform_prefix_bound (l : ℕ) :
    ∃ K : ℕ, 0 < K ∧ ∀ w : List Alphabet, w.length = l →
      ∀ i j, word A w i j ≤ K := by
  let f : (Fin l → Alphabet) × Q × Q → ℕ :=
    fun e => word A (List.ofFn e.1) e.2.1 e.2.2
  let m := Finset.univ.sup f
  refine ⟨m+1, Nat.succ_pos m, ?_⟩
  intro w hw i j
  subst l
  have h : f (w.get, i, j) ≤ m :=
    Finset.le_sup (f := f) (Finset.mem_univ _)
  exact (show word A w i j ≤ m by simpa [f, List.ofFn_get] using h).trans (Nat.le_succ m)

omit [Fintype Alphabet] in
/-- Positive score is exactly an available initial-to-final entry. -/
theorem score_pos_iff (I F : Finset Q) (w : List Alphabet) :
    0 < score A I F w ↔ ∃ i ∈ I, ∃ j ∈ F, 0 < word A w i j := by
  simp only [score, Finset.sum_pos_iff]

omit [Fintype Alphabet] in
/-- A support-identical prefix replacement preserves acceptance after every
unchanged suffix and costs at most its entry bound as a multiplicative factor. -/
theorem replace_prefix_score (I F : Finset Q) (u v suffix : List Alphabet) (K : ℕ)
    (hSupport : Support.ofMatrix (word A v) = Support.ofMatrix (word A u))
    (hBound : ∀ i j, word A v i j ≤ K) :
    (0 < score A I F (v ++ suffix) ↔ 0 < score A I F (u ++ suffix)) ∧
      score A I F (v ++ suffix) ≤ K * score A I F (u ++ suffix) := by
  constructor
  · have hWhole : Support.ofMatrix (word A (v ++ suffix)) =
        Support.ofMatrix (word A (u ++ suffix)) := by
      simp only [word_append, map_mul, hSupport]
    simp only [score_pos_iff, Support.same_ofMatrix hWhole]
  · simp only [score, word_append, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      GlobalGapMatrix.replace_prefix (word A v) (word A u) (word A suffix) K
        (Support.same_ofMatrix hSupport) hBound i j

/-- The threshold and modulus depend only on Boolean support. For every
choice of sufficiently late replacement-prefix length there is a uniform
natural-count cost for all exact shorter targets in the same residue.
The literal suffix of length `n-l` is retained without any modification. -/
theorem exact_residue_shortening (I F : Finset Q) :
    ∃ threshold p : ℕ, 0 < p ∧ ∀ l ≥ threshold, ∃ K : ℕ, 0 < K ∧
      ∀ (w : List Alphabet) (n : ℕ), l ≤ n → n ≤ w.length → w.length ≡ n [MOD p] →
        ∃ v : List Alphabet, v.length = l ∧
          Support.ofMatrix (word A v) = Support.ofMatrix (word A (w.take (w.length-n+l))) ∧
          (v ++ w.drop (w.length-n+l)).length = n ∧
          (0 < score A I F (v ++ w.drop (w.length-n+l)) ↔ 0 < score A I F w) ∧
          score A I F (v ++ w.drop (w.length-n+l)) ≤ K * score A I F w := by
  obtain ⟨c,p,hp,hperiod⟩ := eventual_support_period A
  refine ⟨c,p,hp,?_⟩
  intro l hcl
  obtain ⟨K,hK,hBound⟩ := exists_uniform_prefix_bound A l
  refine ⟨K,hK,?_⟩
  intro w n hln hnw hres
  let k := w.length-n+l
  have hlk : l ≤ k := by omega
  have hkw : k ≤ w.length := by omega
  have hkres : k ≡ l [MOD p] := by
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' hlk).2
    have hd := (Nat.modEq_iff_dvd' hnw).1 hres.symm
    rwa [show k-l = w.length-n by omega]
  obtain ⟨v,hv,hSupport⟩ := hperiod k l (hcl.trans hlk) hcl hkres (w.take k)
    (by simp [List.length_take, min_eq_left hkw])
  obtain ⟨hpos,hscore⟩ :=
    replace_prefix_score A I F (w.take k) v (w.drop k) K hSupport (hBound v hv)
  simp only [List.take_append_drop] at hpos hscore
  refine ⟨v,hv,hSupport,?_,hpos,hscore⟩
  simp only [List.length_append, hv, List.length_drop]
  omega

/-- An accepted long word therefore gives an accepted word at each shorter
late length in its residue, with the same uniform multiplicative overhead. -/
theorem accepted_exact_residue_shortening (I F : Finset Q) :
    ∃ threshold p K : ℕ, 0 < p ∧ 0 < K ∧
      ∀ (w : List Alphabet) (n : ℕ), threshold ≤ n → n ≤ w.length →
      w.length ≡ n [MOD p] → 0 < score A I F w →
        ∃ v : List Alphabet, v.length = n ∧ 0 < score A I F v ∧
          score A I F v ≤ K * score A I F w := by
  obtain ⟨c,p,hp,h⟩ := exact_residue_shortening A I F
  obtain ⟨K,hK,h'⟩ := h c le_rfl
  refine ⟨c,p,K,hp,hK,?_⟩
  intro w n hcn hnw hres hw
  obtain ⟨v,_,_,hlen,hpos,hscore⟩ := h' w n hcn hnw hres
  exact ⟨v ++ w.drop (w.length-n+c),hlen,hpos.mpr hw,hscore⟩

end Words
#print axioms Support.mem_mul
#print axioms Support.ofMatrix
#print axioms support_word
#print axioms eventual_support_period
#print axioms exists_uniform_prefix_bound
#print axioms replace_prefix_score
#print axioms exact_residue_shortening
#print axioms accepted_exact_residue_shortening
end GlobalGapShortening
