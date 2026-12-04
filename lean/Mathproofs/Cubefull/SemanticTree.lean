import Mathproofs.Cubefull.RationalRows
import Mathproofs.Cubefull.IntTree

namespace CubefullSearch.IntBox

namespace SemanticTags

def tags : List Term :=
  [.left 0,.left 1,.left 2,.right 0,.right 1,.right 2,
   .cross 0 0,.cross 0 1,.cross 0 2,.cross 1 0,.cross 1 1,
   .cross 1 2,.cross 2 0,.cross 2 1,.cross 2 2]

theorem all_tags (i : Term) : i ∈ tags := by
  cases i with
  | left j => fin_cases j <;> simp [tags]
  | right j => fin_cases j <;> simp [tags]
  | cross j k => fin_cases j <;> fin_cases k <;> simp [tags]

end SemanticTags

/-- The orientation and cost threshold are global, but the upper affine
height plane is allowed to depend on the current closed cell. -/
structure CostSpec where
  f : QRow
  A : QRow
  a₁ : QRow
  a₂ : QRow
  G : QRow
  g₁ : QRow
  g₂ : QRow
  α : ℚ
  β : ℚ
  threshold : ℚ

def CostSpec.failed (s : CostSpec) (x : Fin 6 → ℚ) : Prop :=
  ∃ i, s.threshold ≤ term (s.f.eval x) (s.A.eval x) (s.a₁.eval x)
    (s.a₂.eval x) (s.G.eval x) (s.g₁.eval x) (s.g₂.eval x) s.α s.β
    ((9/8)*(s.A.eval x*s.G.eval x)) i

def CostSpec.valid (s : CostSpec) : Prop := 0 ≤ s.α ∧ 0 ≤ s.β ∧ s.α+s.β ≤ 1

/-- Either the lower A and upper G bounds, or the upper A and lower G
bounds, certify this plane. Both bounds must be present on the path. -/
structure PlaneWitness where
  second : Bool
  a : ℚ
  g : ℚ
  rowA : Row
  rowG : Row
  denomA : ℕ
  denomG : ℕ

def PlaneWitness.check (w : PlaneWitness) (s : CostSpec) (path : Rows) : Bool :=
  decide (w.rowA ∈ path ∧ w.rowG ∈ path) &&
    (if w.second then
      matchingRow w.rowA w.denomA (s.A.sub (QRow.constant w.a)) &&
      matchingRow w.rowG w.denomG ((QRow.constant w.g).sub s.G)
     else
      matchingRow w.rowA w.denomA ((QRow.constant w.a).sub s.A) &&
      matchingRow w.rowG w.denomG (s.G.sub (QRow.constant w.g)))

def PlaneWitness.plane (w : PlaneWitness) (s : CostSpec) : QRow :=
  (((s.G.scale w.a).add (s.A.scale w.g)).sub (QRow.constant (w.a*w.g))).scale (9/8)

theorem rational_nonpos {r : Row} {d : ℕ} {q : QRow} {x : Fin 6 → ℚ}
    (h : matchingRow r d q = true) (hr : r.eval x ≤ 0) : q.eval x ≤ 0 := by
  obtain ⟨hd, hm⟩ := matchingRow_eval r d q h x
  by_contra! hn
  have hp : 0 < (d : ℚ) * q.eval x := mul_pos hd hn
  linarith

theorem PlaneWitness.sound (w : PlaneWitness) (s : CostSpec) (path : Rows)
    (x : Fin 6 → ℚ) (hc : w.check s path = true) (hp : holds path x) :
    (9/8 : ℚ)*(s.A.eval x*s.G.eval x) ≤ (w.plane s).eval x := by
  have ht :
      (decide (w.rowA ∈ path ∧ w.rowG ∈ path) &&
       (if w.second then
        matchingRow w.rowA w.denomA (s.A.sub (QRow.constant w.a)) &&
        matchingRow w.rowG w.denomG ((QRow.constant w.g).sub s.G)
        else
        matchingRow w.rowA w.denomA ((QRow.constant w.a).sub s.A) &&
        matchingRow w.rowG w.denomG (s.G.sub (QRow.constant w.g)))) = true := hc
  obtain ⟨hm, hf⟩ := Bool.and_eq_true_iff.mp ht
  have hmem : w.rowA ∈ path ∧ w.rowG ∈ path := of_decide_eq_true hm
  simp only [PlaneWitness.plane, QRow.eval_scale, QRow.eval_sub, QRow.eval_add,
    QRow.eval_constant]
  cases hs : w.second
  · rw [if_neg (show ¬ (w.second = true) by simp [hs])] at hf
    obtain ⟨hA, hG⟩ := Bool.and_eq_true_iff.mp hf
    have h₁ := rational_nonpos hA (hp _ hmem.1)
    have h₂ := rational_nonpos hG (hp _ hmem.2)
    simp only [QRow.eval_sub, QRow.eval_constant] at h₁ h₂
    exact h_plane_first _ _ _ _ (sub_nonpos.mp h₁) (sub_nonpos.mp h₂)
  · rw [if_pos hs] at hf
    obtain ⟨hA, hG⟩ := Bool.and_eq_true_iff.mp hf
    have h₁ := rational_nonpos hA (hp _ hmem.1)
    have h₂ := rational_nonpos hG (hp _ hmem.2)
    simp only [QRow.eval_sub, QRow.eval_constant] at h₁ h₂
    exact h_plane_second _ _ _ _ (sub_nonpos.mp h₁) (sub_nonpos.mp h₂)

/-- Both orientation tests fail. Each choice asks for one of the two,
and combines its tag/clearing metadata with the child subtree. -/
inductive SemanticTree where
  | leaf (cert : Witness)
  | cut (r : Row) (lo hi : SemanticTree)
  | choose (second : Bool) (plane : PlaneWitness)
      (alternatives : List (Term × Row × ℕ × SemanticTree))

def SemanticTree.check (first second : CostSpec) : ℕ → SemanticTree → Rows → Bool
  | 0, _, _ => false
  | _+1, .leaf cert, path =>
      CubefullSearch.IntBox.check cert && cert.all (fun p => decide (p.2 ∈ path))
  | k+1, .cut r lo hi, path =>
      lo.check first second k (r :: path) && hi.check first second k (r.neg :: path)
  | k+1, .choose useSecond w opts, path =>
      let s := if useSecond then second else first
      w.check s path &&
        (SemanticTags.tags.all (fun t => opts.any (fun e => decide (e.1 = t))) &&
          opts.all (fun (t,r,d,kid) =>
            matchingRow r d (failedRow s.f s.A s.a₁ s.a₂ s.G s.g₁ s.g₂
               (w.plane s) s.α s.β s.threshold t) &&
            kid.check first second k (r :: path)))

theorem SemanticTree.sound (s₀ s₁ : CostSpec) (h₀ : s₀.valid) (h₁ : s₁.valid)
    (x : Fin 6 → ℚ) (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1)
    (bad₀ : s₀.failed x) (bad₁ : s₁.failed x)
    (k : ℕ) (tree : SemanticTree) (path : Rows)
    (hc : tree.check s₀ s₁ k path = true) (hp : holds path x) : False := by
  induction k generalizing tree path with
  | zero => simp [SemanticTree.check] at hc
  | succ k ih =>
    cases tree with
    | leaf cert =>
      have ht : (CubefullSearch.IntBox.check cert &&
        cert.all (fun p => decide (p.2 ∈ path))) = true := hc
      obtain ⟨ht₀, ht₁⟩ := Bool.and_eq_true_iff.mp ht
      apply CubefullSearch.IntBox.sound cert ht₀
      refine ⟨x,hx,?_⟩
      intro p hm
      exact hp _ (of_decide_eq_true (List.all_eq_true.mp ht₁ p hm))
    | cut r lo hi =>
      have ht : (lo.check s₀ s₁ k (r :: path) && hi.check s₀ s₁ k (r.neg :: path)) = true := hc
      obtain ⟨ht₀, ht₁⟩ := Bool.and_eq_true_iff.mp ht
      by_cases h : r.eval x ≤ 0
      · apply ih lo (r :: path) ht₀
        intro q hq
        rcases List.mem_cons.mp hq with he | he
        · simpa only [he] using h
        · exact hp q he
      · apply ih hi (r.neg :: path) ht₁
        intro q hq
        rcases List.mem_cons.mp hq with he | he
        · rw [he, neg_eval]
          exact neg_nonpos.mpr (le_of_not_ge h)
        · exact hp q he
    | choose useSecond w opts =>
      let s := if useSecond then s₁ else s₀
      have ht : (w.check s path &&
        (SemanticTags.tags.all (fun t => opts.any (fun e => decide (e.1 = t))) &&
          opts.all (fun (t,r,d,kid) =>
            matchingRow r d (failedRow s.f s.A s.a₁ s.a₂ s.G s.g₁ s.g₂
               (w.plane s) s.α s.β s.threshold t) &&
            kid.check s₀ s₁ k (r :: path)))) = true := hc
      obtain ⟨hp₁, ht'⟩ := Bool.and_eq_true_iff.mp ht
      obtain ⟨hall, hcases⟩ := Bool.and_eq_true_iff.mp ht'
      have hs : s.valid ∧ s.failed x := by
        cases useSecond
        · exact ⟨h₀,bad₀⟩
        · exact ⟨h₁,bad₁⟩
      obtain ⟨⟨ha,hb,hab⟩,i,hi⟩ := hs
      have hsome : opts.any (fun e => decide (e.1 = i)) = true :=
        List.all_eq_true.mp hall i (SemanticTags.all_tags i)
      obtain ⟨⟨tag,r,d,kid⟩, hm, hd⟩ := List.any_eq_true.mp hsome
      have htag : tag = i := of_decide_eq_true hd
      have hok :=
        List.all_eq_true.mp hcases (tag,r,d,kid) hm
      obtain ⟨hmatch,hkid⟩ := Bool.and_eq_true_iff.mp hok
      have hrow : r.eval x ≤ 0 :=
        checkedRow_sound s.f s.A s.a₁ s.a₂ s.G s.g₁ s.g₂ (w.plane s)
          s.α s.β _ s.threshold tag r d x hmatch
          (w.sound s path x hp₁ hp) ha hb hab (by simpa only [htag] using hi)
      apply ih kid (r :: path) hkid
      intro q hq
      rcases List.mem_cons.mp hq with he | he
      · simpa only [he] using hrow
      · exact hp q he

end CubefullSearch.IntBox

#print axioms CubefullSearch.IntBox.SemanticTree.sound
