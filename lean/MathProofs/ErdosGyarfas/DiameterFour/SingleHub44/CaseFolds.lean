import MathProofs.ErdosGyarfas.DiameterFour.SingleHub44.CaseF

/-!
# A single hub at order 44: classification of the two folds
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.SingleHub44

open SimpleGraph Finset RootedTree SingleHubFar

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A fold has at most two parents: three would have to use only two layer-two parents in C. -/
theorem nbrAt_le_two_of_fold {h x : V} {f : ℕ → V} (H : SingleHubFar.Hyp G h)
    (hF : FarTree G h x f) {r : V} (dr : G.dist x r = 4) : nbrAt G x r 3 ≤ 2 := by
  by_contra hn
  obtain ⟨p, q, s, hpq, hps, hqs, dp, dq, ds, ap, aq, as⟩ :=
    exists_three_nbrAt (by omega : 3 ≤ nbrAt G x r 3)
  obtain ⟨i, hi, hi', rfl⟩ := hF.tree.cover₃ H.conn dp
  obtain ⟨j, hj, hj', rfl⟩ := hF.tree.cover₃ H.conn dq
  obtain ⟨k, hk, hk', rfl⟩ := hF.tree.cover₃ H.conn ds
  have hij : i ≠ j := fun e => hpq (congrArg f e)
  have hik : i ≠ k := fun e => hps (congrArg f e)
  have hjk : j ≠ k := fun e => hqs (congrArg f e)
  have fij := H.fold_labels hF dr hi hi' hj hj' hij ap aq
  have fik := H.fold_labels hF dr hi hi' hk hk' hik ap as
  have fjk := H.fold_labels hF dr hj hj' hk hk' hjk aq as
  have pi := par_of_anc_three i hi' hi fij.1
  have pj := par_of_anc_three j hj' hj fij.2.1
  have pk := par_of_anc_three k hk' hk fik.2.1
  omega

/-- With no horizontal edge and rim surplus two, the two folds normalize to chart F. -/
theorem false_of_F {h x : V} {f : ℕ → V} (H : SingleHubFar.Hyp G h) (hF : FarTree G h x f)
    (hn : Fintype.card V = 44) (h0 : horiz G x 3 = 0) (b4 : surplus G x 4 = 2) : False := by
  obtain ⟨r₁, dr₁, n₁⟩ := exists_two_le_nbrAt (G := G) (x := x) (i := 3) (j := 4) rfl (by omega)
  obtain ⟨r₂, hr, dr₂, n₂⟩ := exists_second (G := G) (y := x) (r₁ := r₁) (i := 3) (j := 4)
    rfl dr₁ (nbrAt_le_two_of_fold H hF dr₁) (by omega)
  obtain ⟨p₁, p₂, hp, dp₁, dp₂, a₁, a₂⟩ := exists_two_nbrAt n₁
  obtain ⟨i, hi, hi', rfl⟩ := hF.tree.cover₃ H.conn dp₁
  obtain ⟨j, hj, hj', rfl⟩ := hF.tree.cover₃ H.conn dp₂
  have hij : i ≠ j := fun e => hp (congrArg f e)
  have hf := H.fold_labels hF dr₁ hi hi' hj hj' hij a₁ a₂
  obtain ⟨σ, hσ, h1, h2', hm⟩ :=
    normalize_Cn i j hi' hi hj' hj hij hf.1 hf.2.1 hf.2.2
  let f' := f ∘ σ
  have hF' : FarTree G h x f' := farTree_comp hF hσ h1 h2'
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
  obtain ⟨q₁, q₂, hq, dq₁, dq₂, b₁, b₂⟩ := exists_two_nbrAt n₂
  obtain ⟨k, hk, hk', rfl⟩ := hF'.tree.cover₃ H.conn dq₁
  obtain ⟨l, hl, hl', rfl⟩ := hF'.tree.cover₃ H.conn dq₂
  have hkl : k ≠ l := fun e => hq (congrArg f' e)
  have hf' := H.fold_labels hF' dr₂ hk hk' hl hl' hkl b₁ b₂
  have hkC := hf'.1
  have hlC := hf'.2.1
  have hp' := hf'.2.2
  have finishB (b19 : G.Adj r₂ (f' 19)) (b20 : G.Adj r₂ (f' 20)) : False := by
    let f'' := f' ∘ toLeaf 20
    have hF'' : FarTree G h x f'' := hF'.comp_toLeaf (l := 20) (by decide) (by decide)
    apply false_of_F_chart H hF'' hn h0 dr₁ dr₂ hr.symm
    · change G.Adj r₁ (f' (toLeaf 20 18))
      rw [show toLeaf 20 18 = 20 by decide]
      exact ar20
    · change G.Adj r₁ (f' (toLeaf 20 20))
      rw [show toLeaf 20 20 = 18 by decide]
      exact ar18
    · change G.Adj r₂ (f' (toLeaf 20 18))
      rw [show toLeaf 20 18 = 20 by decide]
      exact b20
    · change G.Adj r₂ (f' (toLeaf 20 21))
      rw [show toLeaf 20 21 = 19 by decide]
      exact b19
  rcases labels_of_anc_three k hk' hk hkC with rfl | rfl | rfl | rfl <;>
    rcases labels_of_anc_three l hl' hl hlC with rfl | rfl | rfl | rfl
  all_goals first
    | exact (hkl rfl).elim
    | exact (hp' (by decide)).elim
    | exact false_of_F_chart H hF' hn h0 dr₁ dr₂ hr.symm ar18 ar20 b₁ b₂
    | exact false_of_F_chart H hF' hn h0 dr₁ dr₂ hr.symm ar18 ar20 b₂ b₁
    | exact finishB b₁ b₂
    | exact finishB b₂ b₁
    | exact false_of_same_folds H hF' hr.symm ar18 ar20 b₁ b₂
    | exact false_of_same_folds H hF' hr.symm ar18 ar20 b₂ b₁
    | exact false_of_disjoint_folds H hF' dr₁ dr₂ hr.symm ar18 ar20 b₁ b₂
    | exact false_of_disjoint_folds H hF' dr₁ dr₂ hr.symm ar18 ar20 b₂ b₁

end MathProofs.ErdosGyarfas.DiameterFour.SingleHub44
