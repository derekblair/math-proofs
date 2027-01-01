import MathProofs.DyadicRank.Quadrants

/-! Rectangular zero extension and original row and column indices. -/
namespace DyadicRank.Original
open Matrix SevenProduct SevenWords Quadrants
variable {K : Type} [Field K] {I J U V : Type} [Fintype I] [Fintype J]
  [Fintype U] [Fintype V] {a c d : ℕ}

theorem restrict (X : Matrix J I K) (A : Matrix I J K)
    (r : U → I) (s : V → J) (hr : Function.Injective r) (hs : Function.Injective s)
    (h : ∀ i j, i ∉ Set.range r ∨ j ∉ Set.range s →
      ∀ x y, X x i * A i j * X j y = 0) :
    X * A * X = X.submatrix id r * A.submatrix r s * X.submatrix s id := by
  ext x y
  simp only [Matrix.mul_apply, Finset.sum_mul, submatrix_apply, id_eq]
  symm
  apply Fintype.sum_of_injective s hs
  · intro j hj
    exact Finset.sum_eq_zero fun i _ => h i j (.inr hj) x y
  · intro j
    apply Fintype.sum_of_injective r hr
    · intro i hi
      exact h i (s j) (.inl hi) x y
    · intro i
      rfl

def fill {R : Type} [Zero R] (d : ℕ) (A : Matrix (Fin a) (Fin c) R) : Sq R d :=
  of fun i j => if hi : i.val < a then
    if hj : j.val < c then A ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0

variable (ha : a ≤ d) (hc : c ≤ d)
include ha hc in
theorem crop (A : Matrix (Fin a) (Fin c) K) :
    (fill d A).submatrix (Fin.castLE ha) (Fin.castLE hc) = A := by
  ext i j
  simp [fill]

theorem missed {n : ℕ} (h : n ≤ d) (i : Fin d) (hi : i ∉ Set.range (Fin.castLE h)) :
    ¬ i.val < n := fun e => hi ⟨⟨i,e⟩,rfl⟩

include ha hc in
theorem fill_rank (A : Matrix (Fin a) (Fin c) K) : (fill d A).rank = A.rank := by
  have h := restrict 1 (fill d A) _ _ (Fin.castLE_injective ha) (Fin.castLE_injective hc)
    (by
      intro i j hij x y
      rcases hij with h|h
      · simp [fill,missed ha i h]
      · simp [fill,missed hc j h])
  rw [one_mul,mul_one,crop ha hc] at h
  apply le_antisymm
  · rw [h]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  · simpa only [crop ha hc] using rank_submatrix_le (fill d A) (Fin.castLE ha) (Fin.castLE hc)

include ha hc in
theorem inner (A : Matrix (Fin a) (Fin c) K) (G : Sq K d)
    (hg : fill d A * G * fill d A = fill d A) :
    A * G.submatrix (Fin.castLE hc) (Fin.castLE ha) * A = A := by
  have h := restrict (fill d A) G _ _ (Fin.castLE_injective hc) (Fin.castLE_injective ha)
    (by
      intro i j hij x y
      rcases hij with h|h
      · simp [fill,missed hc i h]
      · simp [fill,missed ha j h])
  rw [hg] at h
  have e := congrArg (fun B : Sq K d => B.submatrix (Fin.castLE ha) (Fin.castLE hc)) h.symm
  rw [submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_mul _ _ _ id _ Function.bijective_id] at e
  simp only [submatrix_submatrix,
    Function.id_comp,Function.comp_id,submatrix_id_id,crop ha hc] at e
  exact e

def depth (a c : ℕ) := Nat.clog 2 (max a c)

theorem fits (a c : ℕ) : max a c ≤ 2^depth a c :=
  Nat.le_pow_clog (by decide : 1 < 2) _

def idx (a c : ℕ) := Fin.castLE ((le_max_left a c).trans (fits a c))
def jdx (a c : ℕ) := Fin.castLE ((le_max_right a c).trans (fits a c))

noncomputable def back (A : Matrix (Fin a) (Fin c) K) :=
  (Quadrants.solve (depth a c) (fill _ A)).submatrix (jdx a c) (idx a c)

theorem back_ok (A : Matrix (Fin a) (Fin c) K) :
    A * back A * A = A ∧ back A * A * back A = back A ∧ (back A).rank = A.rank := by
  let G := Quadrants.solve (depth a c) (fill _ A)
  have u := (le_max_left a c).trans (fits a c)
  have v := (le_max_right a c).trans (fits a c)
  have h := inner u v A G (Quadrants.solve_ok _ _)
  refine ⟨h,?_,le_antisymm ?_ ?_⟩
  · have e := restrict G (fill _ A) _ _ (Fin.castLE_injective u) (Fin.castLE_injective v)
      (by
        intro i j hij x y
        rcases hij with t|t
        · simp [fill,missed u i t]
        · simp [fill,missed v j t])
    rw [show G * fill _ A * G = G from solve_ref _ _,crop u v] at e
    have t := congrArg (fun B : Sq K (2^depth a c) => B.submatrix (jdx a c) (idx a c)) e.symm
    rw [submatrix_mul _ _ _ id _ Function.bijective_id,
      submatrix_mul _ _ _ id _ Function.bijective_id] at t
    simp only [submatrix_submatrix,Function.id_comp,Function.comp_id,submatrix_id_id] at t
    exact t
  · exact (rank_submatrix_le G _ _).trans ((solve_rank _ _).trans (fill_rank u v A)).le
  · calc
      A.rank = (A * back A * A).rank := congrArg Matrix.rank h.symm
      _ ≤ _ := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

def rectangle (T : Kernel) (b p : ℕ) (A : Matrix (Fin a) (Fin c) ℕ) :=
  let z := joint T b p (depth a c) (fill _ A)
  (z.1.submatrix (jdx a c) (idx a c),z.2)

variable {p b : ℕ} [Fact p.Prime]

theorem rectangle_ok (T : Kernel) (ht : Correct T p) (hp : p ≤ 2^b)
    (A : Matrix (Fin a) (Fin c) (ZMod p)) :
    rectangle T b p (words A) = (words (back A),A.rank) := by
  have e : fill (2^depth a c) (words A) = words (fill (2^depth a c) A) := by
    ext i j
    simp only [fill,words,of_apply,map_apply]
    split_ifs <;> simp
  rw [rectangle,e,joint_ok T ht hp,fill_rank ((le_max_left a c).trans (fits a c))
    ((le_max_right a c).trans (fits a c))]
  rfl

def Thin (X : Matrix I J K) (n : ℕ) : Prop :=
  ∃ r : Finset I, ∃ s : Finset J, r.card ≤ n ∧ s.card ≤ n ∧
    ∀ i j, X i j ≠ 0 → i ∈ r ∧ j ∈ s

omit [Fintype I] [Fintype J] in
theorem thin_sub [DecidableEq U] [DecidableEq V] {X : Matrix I J K} {n : ℕ}
    (h : Thin X n) (f : U → I) (g : V → J) (hf : Function.Injective f)
    (hg : Function.Injective g) : Thin (X.submatrix f g) n := by
  classical
  obtain ⟨r,s,hr,hs,t⟩ := h
  refine ⟨r.preimage f hf.injOn,s.preimage g hg.injOn,
    (by rw [Finset.card_preimage]; exact (Finset.card_filter_le _ _).trans hr),
    (by rw [Finset.card_preimage]; exact (Finset.card_filter_le _ _).trans hs),?_⟩
  intro i j hij
  simpa using t (f i) (g j) hij

theorem thin_join {A X Y : Block K d} {m n : ℕ} (hx : Thin X m) (hy : Thin Y n) :
    Thin (combine A X Y) (m+n) := by
  obtain ⟨r,s,hr,hs,t⟩ := hx
  obtain ⟨u,v,hu,hv,w⟩ := hy
  refine ⟨r ∪ u,s ∪ v,(Finset.card_union_le _ _).trans (Nat.add_le_add hr hu),
    (Finset.card_union_le _ _).trans (Nat.add_le_add hs hv),?_⟩
  intro i j h
  have e : combine A X Y = X + (Y - X * (A*Y)) - ((Y-X*(A*Y))*A)*X := by
    unfold combine
    noncomm_ring
  rw [e] at h
  constructor
  · by_contra hi
    simp only [Finset.mem_union,not_or] at hi
    have x (k) : X i k = 0 := by by_contra z; exact hi.1 (t i k z).1
    have y (k) : Y i k = 0 := by by_contra z; exact hi.2 (w i k z).1
    simp [Matrix.mul_apply,x,y] at h
  · by_contra hj
    simp only [Finset.mem_union,not_or] at hj
    have x (k) : X k j = 0 := by by_contra z; exact hj.1 (t k j z).2
    have y (k) : Y k j = 0 := by by_contra z; exact hj.2 (w k j z).2
    simp [Matrix.mul_apply,x,y] at h

theorem blocks {X : Sq K d} {n : ℕ} (h : Thin X n) :
    Thin (fromBlocks X 0 0 0 : Block K d) n ∧ Thin (fromBlocks (0 : Sq K d) 0 X 0 : Block K d) n ∧
    Thin (fromBlocks (0 : Sq K d) X 0 0 : Block K d) n ∧ Thin (fromBlocks (0 : Sq K d) 0 0 X : Block K d) n := by
  obtain ⟨r,s,hr,hs,t⟩ := h
  have l (u : Finset (Fin d)) : (u.image (Sum.inl : Fin d → Fin d ⊕ Fin d)).card ≤ u.card :=
    Finset.card_image_le
  have q (u : Finset (Fin d)) : (u.image (Sum.inr : Fin d → Fin d ⊕ Fin d)).card ≤ u.card :=
    Finset.card_image_le
  refine ⟨⟨_,_,(l r).trans hr,(l s).trans hs,?_⟩,
    ⟨_,_,(q r).trans hr,(l s).trans hs,?_⟩,⟨_,_,(l r).trans hr,(q s).trans hs,?_⟩,
    ⟨_,_,(q r).trans hr,(q s).trans hs,?_⟩⟩
  all_goals
    rintro (i|i) (j|j) <;> simp; exact t i j

theorem thin_solve (m : ℕ) (A : Sq K (2^m)) : Thin (Quadrants.solve m A) A.rank := by
  induction m with
  | zero =>
    by_cases h : A 0 0 = 0
    · refine ⟨∅,∅,by simp,by simp,?_⟩
      intro i j
      fin_cases i; fin_cases j
      simp [Quadrants.solve,h]
    · have hd : A.det ≠ 0 := by rwa [det_fin_one]
      exact ⟨Finset.univ,Finset.univ,by simp [rank_of_det_ne_zero hd],
        by simp [rank_of_det_ne_zero hd],fun _ _ _ => ⟨Finset.mem_univ _,Finset.mem_univ _⟩⟩
  | succ m ih =>
    let e := halves m
    let H := A.submatrix e e
    have hs : Thin (Quadrants.stage (Quadrants.solve m) H) H.rank := by
      rw [stage_rank m H]
      unfold Quadrants.stage
      apply thin_join (blocks (ih _)).1
      apply thin_join (blocks (ih _)).2.1
      exact thin_join (blocks (ih _)).2.2.1 (blocks (ih _)).2.2.2
    rw [show H.rank = A.rank from rank_submatrix A e e] at hs
    rw [Quadrants.solve]
    exact thin_sub hs _ _ e.symm.injective e.symm.injective

theorem thin_back (A : Matrix (Fin a) (Fin c) K) : Thin (back A) A.rank := by
  have h := thin_solve (depth a c) (fill _ A)
  rw [fill_rank ((le_max_left a c).trans (fits a c)) ((le_max_right a c).trans (fits a c))] at h
  exact thin_sub h _ _ (Fin.castLE_injective _) (Fin.castLE_injective _)

structure Result (a c : ℕ) where
  rows : Finset (Fin a)
  cols : Finset (Fin c)
  tests : ℕ

def scan (b : ℕ) (G : Matrix (Fin c) (Fin a) ℕ) : Result a c :=
  let z := fun i j => Bits.zeroTest b (G j i)
  ⟨Finset.univ.filter fun i => ∃ j, (z i j).1 = false,
   Finset.univ.filter fun j => ∃ i, (z i j).1 = false,
   (∑ i, ∑ j, (z i j).2) + (∑ j, ∑ i, (z i j).2)⟩

def discover (T : Kernel) (b p : ℕ) (A : Matrix (Fin a) (Fin c) ℕ) :=
  scan b (rectangle T b p A).1

theorem discover_ok (T : Kernel) (ht : Correct T p) (hp : p ≤ 2^b)
    (A : Matrix (Fin a) (Fin c) (ZMod p)) :
    let z := discover T b p (words A)
    z.rows.card = A.rank ∧ z.cols.card = A.rank ∧
    (A.submatrix (fun i : z.rows => i.val) (fun j : z.cols => j.val)).rank = A.rank ∧
    z.tests = 2*a*c*b := by
  rw [discover,rectangle_ok T ht hp]
  let G := back A
  let z := scan b (words G)
  have test (i j) : Bits.zeroTest b (words G j i) = (decide (G j i = 0), b) := by
    change Bits.zeroTest b (G j i).val = _
    rw [Bits.zeroTest_spec b ((G j i).val_lt.trans_le hp)]
    simp
  have row (i) : i ∈ z.rows ↔ ∃ j, G j i ≠ 0 := by simp [z,scan,test]
  have col (j) : j ∈ z.cols ↔ ∃ i, G j i ≠ 0 := by simp [z,scan,test]
  obtain ⟨u,v,hu,hv,w⟩ := thin_back A
  have hr : z.rows.card ≤ A.rank := by
    refine (Finset.card_le_card ?_).trans hv
    intro i hi
    obtain ⟨j,hj⟩ := (row i).mp hi
    exact (w j i hj).2
  have hc : z.cols.card ≤ A.rank := by
    refine (Finset.card_le_card ?_).trans hu
    intro j hj
    obtain ⟨i,hi⟩ := (col j).mp hj
    exact (w j i hi).1
  let r : z.rows → Fin a := Subtype.val
  let s : z.cols → Fin c := Subtype.val
  have e := restrict G A r s Subtype.val_injective Subtype.val_injective (by
    intro i j h x y
    rcases h with h|h
    · have t : G x i = 0 := by
        by_contra ne
        exact h ⟨⟨i,(row i).mpr ⟨x,ne⟩⟩,rfl⟩
      rw [t,zero_mul,zero_mul]
    · have t : G j y = 0 := by
        by_contra ne
        exact h ⟨⟨j,(col j).mpr ⟨y,ne⟩⟩,rfl⟩
      rw [t,mul_zero])
  have hm : (A.submatrix r s).rank = A.rank := by
    refine le_antisymm (rank_submatrix_le _ _ _) ?_
    calc
      A.rank = (G*A*G).rank := by rw [show G*A*G = G from (back_ok A).2.1]; exact (back_ok A).2.2.symm
      _ ≤ _ := by rw [e]; exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  refine ⟨le_antisymm hr (hm.symm.le.trans ((rank_le_card_height _).trans (Fintype.card_coe _).le)),
    le_antisymm hc (hm.symm.le.trans ((rank_le_card_width _).trans (Fintype.card_coe _).le)),hm,?_⟩
  change z.tests = _
  simp [z,scan,test]
  ring

end DyadicRank.Original
