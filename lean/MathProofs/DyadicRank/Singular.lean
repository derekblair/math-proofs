import MathProofs.DyadicRank.WordAdjugate

/-! Singular adjugates from two stopped Gauss–Jordan runs and one cofactor. -/
noncomputable section
namespace DyadicRank.Bits
open Matrix Finset
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]

/-- Replacing row j of the identity by a dependence kills row j of the
product. Only column j of its adjugate can survive. -/
theorem adj_relation (A : Matrix I I K) (v : I → K) (hv : v ᵥ* A = 0) (j x y : I) :
    A.adjugate x j * v y = v j * A.adjugate x y := by
  let T := (1 : Matrix I I K).updateRow j v
  have hd : T.det = v j := by
    rw [det_eq_sum_mul_adjugate_row T j]
    have he : ∀ z, T.adjugate z j = (1 : Matrix I I K) z j := by
      intro z
      rw [adjugate_apply, show T = (1 : Matrix I I K).updateRow j v from rfl, updateRow_idem, ← adjugate_apply, adjugate_one]
    simp [he, T, one_apply]
  have h : (T * A).adjugate * T = v j • A.adjugate := by
    rw [adjugate_mul_distrib, Matrix.mul_assoc, adjugate_mul, hd, Matrix.mul_smul, Matrix.mul_one]
  have he := congrArg (fun B : Matrix I I K => B x y) h
  change ((T * A).adjugate * T) x y = _ at he
  rw [Matrix.mul_apply, sum_eq_single j] at he
  · simpa [T, updateRow_mul, adjugate_apply, updateRow_idem] using he
  · intro z _ hz
    apply mul_eq_zero_of_left
    rw [adjugate_apply]
    apply det_eq_zero_of_row_eq_zero j
    intro w
    simp [T, updateRow_mul, hv, updateRow_apply, Ne.symm hz]
  · simp

theorem singular_outer (A : Matrix I I K) (u v : I → K)
    (hu : u ᵥ* Aᵀ = 0) (hv : v ᵥ* A = 0) (i j : I) (hi : u i ≠ 0) (hj : v j ≠ 0)
    (x y : I) :
    A.adjugate i j * (u i)⁻¹ * (v j)⁻¹ * u x * v y = A.adjugate x y := by
  have e := adj_relation Aᵀ u hu i j x
  rw [← adjugate_transpose, transpose_apply, transpose_apply] at e
  field_simp
  linear_combination v y * e + u i * adj_relation A v hv j x y

variable [DecidableEq K]

/-- The number of pending columns locates the failed row in the input order. -/
theorem gj_stops {A : Matrix I I K} (ha : A.det = 0) :
    ∀ (cs rs : List I) (M : Matrix I (I ⊕ I) K) (π : I → I), GJInv A cs rs π M →
    let r := gj cs rs M π
    r.2.2.length ≤ rs.length ∧ ∃ i, rs[rs.length - r.2.2.length]? = some i ∧
      (fun w => r.1 i (.inr w)) ᵥ* A = 0 ∧ ∃ w, r.1 i (.inr w) ≠ 0 := by
  intro cs rs
  induction rs generalizing cs with
  | nil =>
    intro M π inv
    have e := congrArg Matrix.det inv.out
    rw [det_mul, ha, mul_zero, det_one] at e
    exact (zero_ne_one e).elim
  | cons i rs ih =>
    intro M π inv
    simp only [gj]
    cases hf : cs.find? (fun c => decide (M i (.inl c) ≠ 0)) with
    | none =>
      refine ⟨inv.len.le, i, by simp [inv.len], ?_, ?_⟩
      · funext y
        change (∑ w, M i (.inr w) * A w y) = 0
        rw [← inv.prod]
        by_cases hy : y ∈ cs
        · simpa using List.find?_eq_none.mp hf y hy
        · rw [inv.done y hy, ite_eq_right (show i ≠ π y from fun e =>
            inv.fresh y hy (by rw [← e]; exact List.mem_cons_self))]
      · by_contra! h
        exact inv.det (det_eq_zero_of_row_eq_zero i h)
    | some c =>
      have hs := List.find?_some hf
      obtain ⟨hk, w, hw, h⟩ := ih _ _ _ (inv.step (List.mem_of_find?_eq_some hf)
        (of_decide_eq_true hs))
      refine ⟨hk.trans (Nat.le_succ _), w, ?_, h⟩
      generalize (gj (cs.erase c) rs (gjStep (M i (.inl c))⁻¹ i c M) (Function.update π c i)).2.2.length = k at hk hw ⊢
      rw [List.length_cons, show rs.length + 1 - k = rs.length - k + 1 by omega,
        List.getElem?_cons_succ]
      exact hw

variable {p : ℕ} [hp : Fact p.Prime]

/-- Read the dependence from the right half and locate a nonzero coordinate. -/
def dependencyW (b p : ℕ) (W : Matrix I I ℕ) : Option (I × (I → ℕ)) × ℕ :=
  let l := (univ : Finset I).toList
  let r := gjW b p l l (augWords W) id
  match l[l.length - r.1.2.2.length]? with
  | none => (none, r.2)
  | some i =>
    let v := fun w => r.1.1 i (.inr w)
    let s := pivotScan b l v
    (s.1.map (fun j => (j, v)), r.2 + s.2)

theorem dependencyW_spec (b : ℕ) (hb : p ≤ 2^b) (A : Matrix I I (ZMod p)) (ha : A.det = 0) :
    ∃ j v, (dependencyW b p (words A)).1 = some (j, fun w => (v w : ZMod p).val) ∧
      v ᵥ* A = 0 ∧ v j ≠ 0 := by
  let l := (univ : Finset I).toList
  have he : augWords (words A) = words (augment A) := by
    ext x y
    cases y with
    | inl => rfl
    | inr z =>
      by_cases h : x = z <;>
        simp [augWords, words, augment, h, ZMod.val_one'' hp.out.ne_one]
  obtain ⟨_, i, hi, hv, w, hw⟩ := gj_stops ha l l _ _ (augment_inv A)
  let v := fun z => (gj l l (augment A) id).1 i (.inr z)
  obtain ⟨j, hj⟩ : ∃ j, (pivotScan b l (fun z => (v z).val)).1 = some j := by
    rw [pivotScan_value b l _ (fun z _ => (ZMod.val_lt _).trans_le hb)]
    cases e : l.find? (fun z => decide ((v z).val ≠ 0)) with
    | some j => exact ⟨j, rfl⟩
    | none =>
      have h := List.find?_eq_none.mp e w (mem_toList.mpr (mem_univ w))
      simp [ZMod.val_eq_zero] at h
      exact (hw h).elim
  refine ⟨j, v, ?_, hv, ?_⟩
  · unfold dependencyW
    simp only [he, gjW_spec b hb, hi, words_apply, hj, Option.map_some, v, l]
  · rw [pivotScan_value b l _ (fun z _ => (ZMod.val_lt _).trans_le hb)] at hj
    simpa [ZMod.val_eq_zero] using List.find?_some hj

theorem dependencyW_cost (b p : ℕ) (W : Matrix I I ℕ) :
    (dependencyW b p W).2 ≤ invertCost b (Fintype.card I) + b * Fintype.card I := by
  let l := (univ : Finset I).toList
  have h := gjW_cost b p l l (augWords W) id rfl
  rw [Nat.add_comm, show l.length = Fintype.card I by simp [l]] at h
  unfold dependencyW
  dsimp only
  split
  · exact h.trans (Nat.le_add_right _ _)
  · apply Nat.add_le_add h
    rename_i i _
    simpa [l] using pivotScan_cost_le b l (fun w => (gjW b p l l (augWords W) id).1.1 i (.inr w))

/-- Two shared reciprocals, one cofactor, then two products per output. -/
def outerW (b p : ℕ) (W : Matrix I I ℕ) (i j : I) (u v : I → ℕ) : Matrix I I ℕ × ℕ :=
  let c := cofactorW b p W i j
  let r := reciprocal b p (u i)
  let s := reciprocal b p (v j)
  let a := times b p c.1 b r.1
  let t := times b p a.1 b s.1
  let entry := fun x y =>
    let m := times b p t.1 b (u x)
    let n := times b p m.1 b (v y)
    (n.1, m.2 + n.2)
  (Matrix.of fun x y => (entry x y).1,
    c.2 + r.2 + s.2 + a.2 + t.2 + ∑ x, ∑ y, (entry x y).2)

def singularW (b p : ℕ) (W : Matrix I I ℕ) : Matrix I I ℕ × ℕ :=
  let r := dependencyW b p Wᵀ
  let s := dependencyW b p W
  let t := match r.1, s.1 with
    | some (i,u), some (j,v) => outerW b p W i j u v
    | _, _ => (0, 0)
  (t.1, r.2 + s.2 + t.2)

def outerCost (b d : ℕ) : ℕ :=
  detCost b d + 2*b*productCost b + 2*b*productCost b + productCost b + productCost b +
    d * (d * (productCost b + productCost b))

theorem outerW_spec (b : ℕ) (hb : p ≤ 2^b) (A : Matrix I I (ZMod p)) (i j : I)
    (u v : I → ZMod p) (hu : u ᵥ* Aᵀ = 0) (hv : v ᵥ* A = 0) (hi : u i ≠ 0) (hj : v j ≠ 0) :
    let t := outerW b p (words A) i j (fun w => (u w).val) (fun w => (v w).val)
    t.1 = words A.adjugate ∧ t.2 ≤ outerCost b (Fintype.card I) := by
  obtain ⟨hc, hcost⟩ := cofactorW_spec b hp.out hb A i j
  simp only [outerW, hc, reciprocal_spec b hb _ hi, reciprocal_spec b hb _ hj,
    times_spec b hb, Finset.sum_const, card_univ, smul_eq_mul]
  constructor
  · ext x y
    exact congrArg ZMod.val (singular_outer A u v hu hv i j hi hj x y)
  · unfold outerCost productCost
    gcongr

theorem singularW_spec (b k : ℕ) (hb : p ≤ 2^b) (A : Matrix I I (ZMod p)) (ha : A.det = 0) :
    (singularW b p (words A)).1 = words A.adjugate ∧
    (singularW b p (words A)).2 ≤ 19 * (Fintype.card I)^3 * perCube b k := by
  obtain ⟨i,u,hr,hu,hi⟩ := dependencyW_spec b hb Aᵀ ((det_transpose A).trans ha)
  obtain ⟨j,v,hs,hv,hj⟩ := dependencyW_spec b hb A ha
  simp only [singularW, show (words A)ᵀ = words Aᵀ from rfl, hr, hs]
  have ht := outerW_spec b hb A i j u v hu hv hi hj
  refine ⟨ht.1, (Nat.add_le_add (Nat.add_le_add (dependencyW_cost b p (words Aᵀ))
    (dependencyW_cost b p (words A))) ht.2).trans ?_⟩
  generalize hd : Fintype.card I = d
  have h1 : 1 ≤ d := hd ▸ Fintype.card_pos_iff.mpr ⟨i⟩
  have h2 : d ≤ d^3 := Nat.le_self_pow (by decide) _
  have h3 : d*d ≤ d^3 := by rw [← pow_two]; exact Nat.pow_le_pow_right h1 (by decide)
  have h4 : 1 ≤ d^3 := h1.trans h2
  have h5 : b*d ≤ d^3 * perCube b k := by
    rw [mul_comm]; exact Nat.mul_le_mul h2 (by unfold perCube; omega)
  have h6 : (2*b+1)*productCost b ≤ d^3 * perCube b k :=
    le_trans (by unfold perCube; omega : (2*b+1)*productCost b ≤ perCube b k)
      (Nat.le_mul_of_pos_left _ h4)
  have h7 := Nat.mul_le_mul h3 (productCost_le_perCube b k)
  unfold outerCost
  have h8 := invertCost_le b k d
  have h9 := detCost_le b k d
  simp only [Nat.add_mul, Nat.one_mul, Nat.mul_add, ← Nat.mul_assoc] at h6 ⊢
  rw [Nat.mul_assoc 4] at h8
  rw [Nat.mul_assoc 3] at h9
  rw [Nat.mul_assoc 19]
  omega

/-- Uniform dispatch on the determinant word. The zero test is charged
even in dimension zero. -/
def uniformAdjW (b p : ℕ) (W : Matrix I I ℕ) : Matrix I I ℕ × ℕ :=
  let e := (Fintype.equivFin I).symm
  let d := detW b p (Fintype.card I) (W.submatrix e e)
  let z := zeroTest b d.1
  let t := if z.1 then singularW b p W else
    let r := invert b p W
    let s := scaleWords b p d.1 r.1
    (s.1, r.2 + s.2)
  (t.1, d.2 + z.2 + t.2)

theorem uniformAdjW_spec (b k : ℕ) (hb : p ≤ 2^b) (A : Matrix I I (ZMod p)) :
    (uniformAdjW b p (words A)).1 = words A.adjugate ∧
    (uniformAdjW b p (words A)).2 ≤ b + 22 * (Fintype.card I)^3 * perCube b k := by
  let e := (Fintype.equivFin I).symm
  have hd := detW_spec b hb _ (A.submatrix e e)
  rw [show words (A.submatrix e e) = (words A).submatrix e e from rfl,
    Matrix.det_submatrix_equiv_self e] at hd
  dsimp [e] at hd
  have hc := hd.2.trans (detCost_le b k _)
  have hz := zeroTest_spec b ((ZMod.val_lt A.det).trans_le hb)
  simp only [uniformAdjW, hd.1, hz, ZMod.val_eq_zero, decide_eq_true_eq]
  rw [Nat.mul_assoc 3] at hc
  rw [Nat.mul_assoc 22]
  by_cases ha : A.det = 0
  · rw [ite_eq_left ha]
    obtain ⟨he, ht⟩ := singularW_spec b k hb A ha
    rw [Nat.mul_assoc 19] at ht
    exact ⟨he, by omega⟩
  · rw [ite_eq_right ha]
    have hi := invert_val b hb A ha
    have ht := (invert_cost b p (words A)).trans (invertCost_le b k _)
    rw [Nat.mul_assoc 4] at ht
    obtain ⟨hs, hm⟩ := scaleWords_spec b hp.out hb A.det A⁻¹
    simp only [hi, hs, hm, ← adjugate_eq_det_smul_inv A ha]
    have hpow : Fintype.card I * Fintype.card I ≤ (Fintype.card I)^3 := by
      rw [← pow_two]
      rcases Nat.eq_zero_or_pos (Fintype.card I) with h | h
      · simp [h]
      exact Nat.pow_le_pow_right h (by decide)
    have hm' := Nat.mul_le_mul hpow (productCost_le_perCube b k)
    rw [Nat.mul_assoc] at hm'
    constructor
    · trivial
    omega

end DyadicRank.Bits
