import MathProofs.ErdosGyarfas.DiameterFour.SingleHub44.CaseFolds

/-!
# Three folds at a far root

After normalizing one fold to parents `18, 20`, every other fold uses that pair, `{18,21}`, or
`{19,20}`. Three folds therefore repeat a parent pair or contain complementary pairs.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.SingleHub43

open SimpleGraph Finset RootedTree SingleHubFar

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Two different folds with the same parents close a `C₄`. -/
theorem false_of_shared_fold {h x : V} {f : ℕ → V} (H : SingleHubFar.Hyp G h)
    (hF : FarTree G h x f) {r₁ r₂ : V} (hr : r₁ ≠ r₂) {i j : ℕ}
    (hi : i < 22) (hj : j < 22) (hij : i ≠ j)
    (a₁ : G.Adj r₁ (f i)) (a₂ : G.Adj r₁ (f j))
    (b₁ : G.Adj r₂ (f i)) (b₂ : G.Adj r₂ (f j)) : False := by
  have hn : f i ≠ f j := fun e => hij (hF.tree.inj i hi j hj e)
  exact H.no4 (hasCycleOfLength_four a₁ b₁.symm b₂ a₂.symm hr hn)

/-- A second fold has one of three parent pairs after the first is normalized to `18, 20`. -/
theorem fold_parents {h x : V} {f : ℕ → V} (H : SingleHubFar.Hyp G h)
    (hF : FarTree G h x f) {r₁ r₂ : V} (dr₁ : G.dist x r₁ = 4) (dr₂ : G.dist x r₂ = 4)
    (hr : r₁ ≠ r₂) (a18 : G.Adj r₁ (f 18)) (a20 : G.Adj r₁ (f 20))
    (n₂ : 2 ≤ nbrAt G x r₂ 3) :
    (G.Adj r₂ (f 18) ∧ G.Adj r₂ (f 20)) ∨
      (G.Adj r₂ (f 18) ∧ G.Adj r₂ (f 21)) ∨
      (G.Adj r₂ (f 19) ∧ G.Adj r₂ (f 20)) := by
  obtain ⟨q₁, q₂, hq, dq₁, dq₂, b₁, b₂⟩ := exists_two_nbrAt n₂
  obtain ⟨k, hk, hk', rfl⟩ := hF.tree.cover₃ H.conn dq₁
  obtain ⟨l, hl, hl', rfl⟩ := hF.tree.cover₃ H.conn dq₂
  have hkl : k ≠ l := fun e => hq (congrArg f e)
  have hf := H.fold_labels hF dr₂ hk hk' hl hl' hkl b₁ b₂
  have hp := hf.2.2
  rcases SingleHub44.labels_of_anc_three k hk' hk hf.1 with rfl | rfl | rfl | rfl <;>
    rcases SingleHub44.labels_of_anc_three l hl' hl hf.2.1 with rfl | rfl | rfl | rfl
  all_goals first
    | exact (hkl rfl).elim
    | exact (hp (by decide)).elim
    | exact Or.inl ⟨b₁, b₂⟩
    | exact Or.inl ⟨b₂, b₁⟩
    | exact Or.inr (Or.inl ⟨b₁, b₂⟩)
    | exact Or.inr (Or.inl ⟨b₂, b₁⟩)
    | exact Or.inr (Or.inr ⟨b₁, b₂⟩)
    | exact Or.inr (Or.inr ⟨b₂, b₁⟩)
    | exact (SingleHub44.false_of_disjoint_folds H hF dr₁ dr₂ hr a18 a20 b₁ b₂).elim
    | exact (SingleHub44.false_of_disjoint_folds H hF dr₁ dr₂ hr a18 a20 b₂ b₁).elim

/-- The crossed pairs `{18,21}` and `{19,20}` become complementary after exchanging 20 and 21. -/
theorem false_of_cross_folds {h x : V} {f : ℕ → V} (H : SingleHubFar.Hyp G h)
    (hF : FarTree G h x f) {r₁ r₂ : V} (dr₁ : G.dist x r₁ = 4) (dr₂ : G.dist x r₂ = 4)
    (hr : r₁ ≠ r₂) (a18 : G.Adj r₁ (f 18)) (a21 : G.Adj r₁ (f 21))
    (b19 : G.Adj r₂ (f 19)) (b20 : G.Adj r₂ (f 20)) : False := by
  let f' := f ∘ swapLeaves 9
  have hF' : FarTree G h x f' := hF.comp_swapLeaves (by decide) (by decide)
  apply SingleHub44.false_of_disjoint_folds H hF' dr₁ dr₂ hr
  · change G.Adj r₁ (f (swapLeaves 9 18))
    rw [show swapLeaves 9 18 = 18 by decide]
    exact a18
  · change G.Adj r₁ (f (swapLeaves 9 20))
    rw [show swapLeaves 9 20 = 21 by decide]
    exact a21
  · change G.Adj r₂ (f (swapLeaves 9 19))
    rw [show swapLeaves 9 19 = 19 by decide]
    exact b19
  · change G.Adj r₂ (f (swapLeaves 9 21))
    rw [show swapLeaves 9 21 = 20 by decide]
    exact b20

/-- **Three folds are impossible** in the tightly rooted single-hub charts. -/
theorem false_of_three_folds {h x : V} {f : ℕ → V} (H : SingleHubFar.Hyp G h)
    (hF : FarTree G h x f) {r₁ r₂ r₃ : V}
    (dr₁ : G.dist x r₁ = 4) (dr₂ : G.dist x r₂ = 4) (dr₃ : G.dist x r₃ = 4)
    (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃)
    (n₁ : 2 ≤ nbrAt G x r₁ 3) (n₂ : 2 ≤ nbrAt G x r₂ 3)
    (n₃ : 2 ≤ nbrAt G x r₃ 3) : False := by
  obtain ⟨p₁, p₂, hp, dp₁, dp₂, a₁, a₂⟩ := exists_two_nbrAt n₁
  obtain ⟨i, hi, hi', rfl⟩ := hF.tree.cover₃ H.conn dp₁
  obtain ⟨j, hj, hj', rfl⟩ := hF.tree.cover₃ H.conn dp₂
  have hij : i ≠ j := fun e => hp (congrArg f e)
  have hf := H.fold_labels hF dr₁ hi hi' hj hj' hij a₁ a₂
  obtain ⟨σ, hσ, h1, h2, hm⟩ :=
    SingleHub44.normalize_Cn i j hi' hi hj' hj hij hf.1 hf.2.1 hf.2.2
  let f' := f ∘ σ
  have hF' : FarTree G h x f' := SingleHub44.farTree_comp hF hσ h1 h2
  have ar : G.Adj r₁ (f' 18) ∧ G.Adj r₁ (f' 20) := by
    rcases hm with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · change G.Adj r₁ (f (σ 18)) ∧ G.Adj r₁ (f (σ 20))
      rw [e1, e2]
      exact ⟨a₁, a₂⟩
    · change G.Adj r₁ (f (σ 18)) ∧ G.Adj r₁ (f (σ 20))
      rw [e1, e2]
      exact ⟨a₂, a₁⟩
  have ar18 := ar.1
  have ar20 := ar.2
  rcases fold_parents H hF' dr₁ dr₂ h12 ar18 ar20 n₂ with b | b | b <;>
    rcases fold_parents H hF' dr₁ dr₃ h13 ar18 ar20 n₃ with c | c | c
  all_goals first
    | exact false_of_shared_fold H hF' h12 (i := 18) (j := 20) (by decide) (by decide)
        (by decide) ar18 ar20 b.1 b.2
    | exact false_of_shared_fold H hF' h13 (i := 18) (j := 20) (by decide) (by decide)
        (by decide) ar18 ar20 c.1 c.2
    | exact false_of_shared_fold H hF' h23 (i := 18) (j := 21) (by decide) (by decide)
        (by decide) b.1 b.2 c.1 c.2
    | exact false_of_shared_fold H hF' h23 (i := 19) (j := 20) (by decide) (by decide)
        (by decide) b.1 b.2 c.1 c.2
    | exact false_of_cross_folds H hF' dr₂ dr₃ h23 b.1 b.2 c.1 c.2
    | exact false_of_cross_folds H hF' dr₃ dr₂ h23.symm c.1 c.2 b.1 b.2

/-- With surplus at least three and two folds of exactly two parents, there is a third fold. -/
theorem exists_third {y r₁ r₂ : V} {i j : ℕ} (hj : j = i + 1)
    (hne : r₁ ≠ r₂) (h₁ : G.dist y r₁ = j) (h₂ : G.dist y r₂ = j)
    (n₁ : 2 ≤ nbrAt G y r₁ i) (n₂ : 2 ≤ nbrAt G y r₂ i)
    (m₁ : nbrAt G y r₁ i ≤ 2) (m₂ : nbrAt G y r₂ i ≤ 2)
    (hs : 3 ≤ surplus G y j) :
    ∃ r₃, r₃ ≠ r₁ ∧ r₃ ≠ r₂ ∧ G.dist y r₃ = j ∧ 2 ≤ nbrAt G y r₃ i := by
  classical
  subst hj
  by_contra hno
  unfold surplus at hs
  rw [Nat.add_sub_cancel, ← add_sum_erase _ _ (mem_layer.mpr h₁),
    ← add_sum_erase _ _ (mem_erase.mpr ⟨Ne.symm hne, mem_layer.mpr h₂⟩)] at hs
  have hzero : ∑ w ∈ ((layer G y (i + 1)).erase r₁).erase r₂,
      (nbrAt G y w i - 1) = 0 := sum_eq_zero fun w hw => by
    have hw₂ := mem_erase.mp hw
    have hw₁ := mem_erase.mp hw₂.2
    have : ¬2 ≤ nbrAt G y w i := fun h2 =>
      hno ⟨w, hw₁.1, hw₂.1, mem_layer.mp hw₁.2, h2⟩
    omega
  omega

/-- Order 43 rules out three folds by the counting argument. -/
theorem false_of_no_horizontal {h x : V} {f : ℕ → V} (H : SingleHubFar.Hyp G h)
    (hF : FarTree G h x f) (_hn : Fintype.card V = 43)
    (_h0 : horiz G x 3 = 0) (b4 : surplus G x 4 = 3) : False := by
  obtain ⟨r₁, dr₁, n₁⟩ := exists_two_le_nbrAt (G := G) (x := x) (i := 3) (j := 4) rfl (by omega)
  obtain ⟨r₂, h12, dr₂, n₂⟩ := exists_second (G := G) (y := x) (r₁ := r₁) (i := 3) (j := 4)
    rfl dr₁ (SingleHub44.nbrAt_le_two_of_fold H hF dr₁) (by omega)
  obtain ⟨r₃, h31, h32, dr₃, n₃⟩ := exists_third (G := G) (y := x) (r₁ := r₁) (r₂ := r₂)
    (i := 3) (j := 4) rfl h12.symm dr₁ dr₂ n₁ n₂
    (SingleHub44.nbrAt_le_two_of_fold H hF dr₁)
    (SingleHub44.nbrAt_le_two_of_fold H hF dr₂) (by omega)
  exact false_of_three_folds H hF dr₁ dr₂ dr₃ h12.symm h31.symm h32.symm n₁ n₂ n₃

end MathProofs.ErdosGyarfas.DiameterFour.SingleHub43
