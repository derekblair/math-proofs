import MathProofs.ErdosGyarfas.DiameterFour.SingleHub42H.Chart
import MathProofs.ErdosGyarfas.DiameterFour.SingleHubRim

/-!
# A single hub at order 42, two horizontal edges and no folds: chart labelling

Given a far root `x` with `horiz₃ = 4` (two distinct horizontal edges `(a₁, b₁)` and `(a₂, b₂)`
inside layer three) and `b₄ = 0` (actually not even needed directly for the labelling, since
`Completion.bijective_of_labelling` deduces injectivity from `Fintype.card V = 42` and the
chart-closedness and distance conditions), this file proves:

* `exists_two_horizontal`: `horiz G x 3 = 4` yields two distinct ordered horizontal edges
  `(a₁, b₁)` and `(a₂, b₂)` in `[10, 22)`;
* `unique_two_horizontal`: no other edge lies inside layer three;
* `exists_labels`: a chart labelling `g : ℕ → V` of `SingleHub42H.E a₁ b₁ a₂ b₂` agreeing with
  the rooted tree on `0, …, 21` and assigning the `20` rim slots `22, …, 41`.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.SingleHub42H

open SimpleGraph Finset RootedTree SingleHubFar

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The cardinality of ordered adjacent pairs in layer three equals `horiz G x 3`. -/
private theorem card_horizPairs (x : V) :
    #(((layer G x 3) ×ˢ (layer G x 3)).filter fun p => G.Adj p.1 p.2) = horiz G x 3 := by
  classical
  unfold horiz
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [nbrAt, Finset.card_filter]

/-- When `horiz G x 3 = 4`, there exist two distinct ordered edges `(a₁, b₁)` and `(a₂, b₂)`
inside layer three of the rooted tree. -/
theorem exists_two_horizontal {x : V} {f : ℕ → V} (hc : G.Connected) (hf : IsTree G x f)
    (h4 : horiz G x 3 = 4) :
    ∃ a₁ b₁ a₂ b₂ : ℕ, 10 ≤ a₁ ∧ a₁ < b₁ ∧ b₁ < 22 ∧ 10 ≤ a₂ ∧ a₂ < b₂ ∧ b₂ < 22 ∧
      (a₁, b₁) ≠ (a₂, b₂) ∧ G.Adj (f a₁) (f b₁) ∧ G.Adj (f a₂) (f b₂) := by
  classical
  set P := ((layer G x 3) ×ˢ (layer G x 3)).filter fun p => G.Adj p.1 p.2
  have hP : #P = 4 := (card_horizPairs x).trans h4
  obtain ⟨⟨u₁, v₁⟩, hp₁⟩ := Finset.card_pos.mp (by omega : 0 < #P)
  rw [Finset.mem_filter, Finset.mem_product, mem_layer, mem_layer] at hp₁
  obtain ⟨i₁, hi₁, hi₁', rfl⟩ := hf.cover₃ hc hp₁.1.1
  obtain ⟨j₁, hj₁, hj₁', rfl⟩ := hf.cover₃ hc hp₁.1.2
  have hij₁ : i₁ ≠ j₁ := fun e => hp₁.2.ne (congrArg f e)
  have ord₁ : ∃ a₁ b₁, 10 ≤ a₁ ∧ a₁ < b₁ ∧ b₁ < 22 ∧ G.Adj (f a₁) (f b₁) := by
    rcases lt_or_gt_of_ne hij₁ with h | h
    · exact ⟨i₁, j₁, hi₁, h, hj₁', hp₁.2⟩
    · exact ⟨j₁, i₁, hj₁, h, hi₁', hp₁.2.symm⟩
  obtain ⟨a₁, b₁, ha₁, hab₁, hb₁, hadj₁⟩ := ord₁
  set Q₁ : Finset (V × V) := {(f a₁, f b₁), (f b₁, f a₁)}
  have hQ₁_le : #Q₁ ≤ 2 := Finset.card_le_two
  have hdiff : 0 < #(P \ Q₁) := by
    have := Finset.card_sdiff_add_card_inter P Q₁
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := P) (s₂ := Q₁))
    omega
  obtain ⟨⟨u₂, v₂⟩, hp₂⟩ := Finset.card_pos.mp hdiff
  rw [Finset.mem_sdiff] at hp₂
  have hnotQ₁ : (u₂, v₂) ∉ Q₁ := hp₂.2
  have hp₂' := hp₂.1
  rw [Finset.mem_filter, Finset.mem_product, mem_layer, mem_layer] at hp₂'
  obtain ⟨i₂, hi₂, hi₂', rfl⟩ := hf.cover₃ hc hp₂'.1.1
  obtain ⟨j₂, hj₂, hj₂', rfl⟩ := hf.cover₃ hc hp₂'.1.2
  have hij₂ : i₂ ≠ j₂ := fun e => hp₂'.2.ne (congrArg f e)
  rcases lt_or_gt_of_ne hij₂ with h | h
  · refine ⟨a₁, b₁, i₂, j₂, ha₁, hab₁, hb₁, hi₂, h, hj₂', ?_, hadj₁, hp₂'.2⟩
    rintro e
    rcases Prod.mk.inj e with ⟨rfl, rfl⟩
    exact hnotQ₁ (by simp [Q₁])
  · refine ⟨a₁, b₁, j₂, i₂, ha₁, hab₁, hb₁, hj₂, h, hi₂', ?_, hadj₁, hp₂'.2.symm⟩
    rintro e
    rcases Prod.mk.inj e with ⟨rfl, rfl⟩
    exact hnotQ₁ (by simp [Q₁])

/-- When `horiz G x 3 = 4`, no edge inside layer three exists other than `(f a₁, f b₁)` and
`(f a₂, f b₂)`. -/
theorem unique_two_horizontal {x : V} {f : ℕ → V} (hf : IsTree G x f)
    {a₁ b₁ a₂ b₂ : ℕ} (ha₁ : 10 ≤ a₁) (h₁ : a₁ < b₁) (hb₁ : b₁ < 22)
    (ha₂ : 10 ≤ a₂) (h₂ : a₂ < b₂) (hb₂ : b₂ < 22) (hne : (a₁, b₁) ≠ (a₂, b₂))
    (hab₁ : G.Adj (f a₁) (f b₁)) (hab₂ : G.Adj (f a₂) (f b₂)) (h4 : horiz G x 3 = 4)
    {c d : V} (hc : G.dist x c = 3) (hd : G.dist x d = 3) (hcd : G.Adj c d) :
    (c = f a₁ ∧ d = f b₁) ∨ (c = f b₁ ∧ d = f a₁) ∨
      (c = f a₂ ∧ d = f b₂) ∨ (c = f b₂ ∧ d = f a₂) := by
  classical
  set P := ((layer G x 3) ×ˢ (layer G x 3)).filter fun p => G.Adj p.1 p.2
  have hP : #P = 4 := (card_horizPairs x).trans h4
  have da₁ : G.dist x (f a₁) = 3 := (hf.dists_three ha₁ (by omega)).1
  have db₁ : G.dist x (f b₁) = 3 := (hf.dists_three (by omega) hb₁).1
  have da₂ : G.dist x (f a₂) = 3 := (hf.dists_three ha₂ (by omega)).1
  have db₂ : G.dist x (f b₂) = 3 := (hf.dists_three (by omega) hb₂).1
  set Q : Finset (V × V) := {(f a₁, f b₁), (f b₁, f a₁), (f a₂, f b₂), (f b₂, f a₂)}
  have hQP : Q ⊆ P := by
    intro p hp
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hp
    rw [Finset.mem_filter, Finset.mem_product, mem_layer, mem_layer]
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨⟨da₁, db₁⟩, hab₁⟩
    · exact ⟨⟨db₁, da₁⟩, hab₁.symm⟩
    · exact ⟨⟨da₂, db₂⟩, hab₂⟩
    · exact ⟨⟨db₂, da₂⟩, hab₂.symm⟩
  have inj22 : ∀ i < 22, ∀ j < 22, f i = f j → i = j := fun i hi j hj e => hf.inj i hi j hj e
  have n12 : (f a₁, f b₁) ≠ (f b₁, f a₁) := by
    intro e; rcases Prod.mk.inj e with ⟨e1, -⟩
    have := inj22 a₁ (by omega) b₁ hb₁ e1; omega
  have n13 : (f a₁, f b₁) ≠ (f a₂, f b₂) := by
    intro e; rcases Prod.mk.inj e with ⟨e1, e2⟩
    have := inj22 a₁ (by omega) a₂ (by omega) e1
    have := inj22 b₁ hb₁ b₂ hb₂ e2
    exact hne (Prod.ext ‹_› ‹_›)
  have n14 : (f a₁, f b₁) ≠ (f b₂, f a₂) := by
    intro e; rcases Prod.mk.inj e with ⟨e1, e2⟩
    have := inj22 a₁ (by omega) b₂ hb₂ e1
    have := inj22 b₁ hb₁ a₂ (by omega) e2; omega
  have n23 : (f b₁, f a₁) ≠ (f a₂, f b₂) := by
    intro e; rcases Prod.mk.inj e with ⟨e1, e2⟩
    have := inj22 b₁ hb₁ a₂ (by omega) e1
    have := inj22 a₁ (by omega) b₂ hb₂ e2; omega
  have n24 : (f b₁, f a₁) ≠ (f b₂, f a₂) := by
    intro e; rcases Prod.mk.inj e with ⟨e1, e2⟩
    have := inj22 b₁ hb₁ b₂ hb₂ e1
    have := inj22 a₁ (by omega) a₂ (by omega) e2
    exact hne (Prod.ext ‹_› ‹_›)
  have n34 : (f a₂, f b₂) ≠ (f b₂, f a₂) := by
    intro e; rcases Prod.mk.inj e with ⟨e1, -⟩
    have := inj22 a₂ (by omega) b₂ hb₂ e1; omega
  have hQ : #Q = 4 := by
    simp only [Q]
    rw [Finset.card_insert_of_notMem (by simp [n12, n13, n14]),
      Finset.card_insert_of_notMem (by simp [n23, n24]),
      Finset.card_insert_of_notMem (by simp [n34]), Finset.card_singleton]
  have hEq : Q = P := Finset.eq_of_subset_of_card_le hQP (by omega)
  have hmem : (c, d) ∈ Q := by
    rw [hEq, Finset.mem_filter, Finset.mem_product, mem_layer, mem_layer]
    exact ⟨⟨hc, hd⟩, hcd⟩
  simp only [Q, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
  exact hmem

/-- Every vertex represented in the rooted tree of a far root is cubic. -/
private theorem cubic_tree {h x : V} {f : ℕ → V} (C : SingleHubCore.Core G h)
    (hF : FarTree G h x f) {l : ℕ} (hl : l < 22) : G.degree (f l) = 3 := by
  apply C.cubic
  apply C.ne_of_far hF.far
  rw [hF.tree.dist l hl]
  exact lay_le_three l hl

/-- Label the order-42 chart `E a₁ b₁ a₂ b₂` at a far-root tree with two distinct horizontal
edges `(a₁, b₁)` and `(a₂, b₂)` and `horiz₃ = 4`. -/
theorem exists_labels {h x : V} {f : ℕ → V} (C : SingleHubCore.Core G h)
    (hF : FarTree G h x f) (h4 : horiz G x 3 = 4)
    {a₁ b₁ a₂ b₂ : ℕ} (ha₁ : 10 ≤ a₁) (h₁ : a₁ < b₁) (hb₁ : b₁ < 22)
    (ha₂ : 10 ≤ a₂) (h₂ : a₂ < b₂) (hb₂ : b₂ < 22) (hne : (a₁, b₁) ≠ (a₂, b₂))
    (hab₁ : G.Adj (f a₁) (f b₁)) (hab₂ : G.Adj (f a₂) (f b₂)) :
    ∃ g : ℕ → V, (∀ i < 22, g i = f i) ∧
      (∀ e ∈ E a₁ b₁ a₂ b₂, e.1 < 42 ∧ e.2 < 42) ∧
      (∀ e ∈ E a₁ b₁ a₂ b₂, G.Adj (g e.1) (g e.2)) ∧
      (∀ i ∈ cl, ∀ w, G.Adj (g i) w →
        ∃ j, ((i, j) ∈ E a₁ b₁ a₂ b₂ ∨ (j, i) ∈ E a₁ b₁ a₂ b₂) ∧ w = g j) ∧
      (∀ l, 10 ≤ l → l < 22 → ∀ w, G.Adj (f l) w → G.dist x w = 4 →
        ∃ j, j < slotCount a₁ b₁ a₂ b₂ l ∧ w = g (rimLabel a₁ b₁ a₂ b₂ l j)) ∧
      (∀ i < 42, i ∉ cl → 4 ≤ G.dist (g 0) (g i)) := by
  classical
  have ha₁' : a₁ < 22 := by omega
  have ha₂' : a₂ < 22 := by omega
  have hb₁10 : 10 ≤ b₁ := by omega
  have hb₂10 : 10 ≤ b₂ := by omega
  have da₁ : G.dist x (f a₁) = 3 := (hF.tree.dists_three ha₁ ha₁').1
  have db₁ : G.dist x (f b₁) = 3 := (hF.tree.dists_three hb₁10 hb₁).1
  have da₂ : G.dist x (f a₂) = 3 := (hF.tree.dists_three ha₂ ha₂').1
  have db₂ : G.dist x (f b₂) = 3 := (hF.tree.dists_three hb₂10 hb₂).1
  have hu : ∀ {c d : V}, G.dist x c = 3 → G.dist x d = 3 → G.Adj c d →
      (c = f a₁ ∧ d = f b₁) ∨ (c = f b₁ ∧ d = f a₁) ∨
        (c = f a₂ ∧ d = f b₂) ∨ (c = f b₂ ∧ d = f a₂) :=
    fun hc hd hcd => unique_two_horizontal hF.tree ha₁ h₁ hb₁ ha₂ h₂ hb₂ hne hab₁ hab₂ h4 hc hd hcd
  have partner₁ : ∀ {l : ℕ}, l = a₁ ∨ l = b₁ → ∃ u, G.Adj (f l) u ∧ G.dist x u = 3 ∧
      ((l = a₁ ∧ u = f b₁) ∨ (l = b₁ ∧ u = f a₁)) := by
    intro l hl
    rcases hl with rfl | rfl
    · exact ⟨f b₁, hab₁, db₁, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨f a₁, hab₁.symm, da₁, Or.inr ⟨rfl, rfl⟩⟩
  have partner₂ : ∀ {l : ℕ}, l = a₂ ∨ l = b₂ → ∃ u, G.Adj (f l) u ∧ G.dist x u = 3 ∧
      ((l = a₂ ∧ u = f b₂) ∨ (l = b₂ ∧ u = f a₂)) := by
    intro l hl
    rcases hl with rfl | rfl
    · exact ⟨f b₂, hab₂, db₂, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨f a₂, hab₂.symm, da₂, Or.inr ⟨rfl, rfl⟩⟩
  have rim_exists (l : ℕ) : ∃ q : ℕ → V,
      (10 ≤ l → l < 22 → ∀ j < slotCount a₁ b₁ a₂ b₂ l,
        G.Adj (f l) (q j) ∧ G.dist x (q j) = 4) ∧
      (10 ≤ l → l < 22 → ∀ w, G.Adj (f l) w →
        w = f (par l) ∨ (l = a₁ ∧ w = f b₁) ∨ (l = b₁ ∧ w = f a₁) ∨
          (l = a₂ ∧ w = f b₂) ∨ (l = b₂ ∧ w = f a₂) ∨
          ∃ j < slotCount a₁ b₁ a₂ b₂ l, w = q j) := by
    by_cases hl : 10 ≤ l ∧ l < 22
    · rcases hl with ⟨hl, hl'⟩
      have cub := cubic_tree C hF hl'
      have dl : G.dist x (f l) = 3 := (hF.tree.dists_three hl hl').1
      by_cases hi1 : l = a₁ ∨ l = b₁
      · obtain ⟨u₁, hu₁, du₁, huc₁⟩ := partner₁ hi1
        by_cases hi2 : l = a₂ ∨ l = b₂
        · obtain ⟨u₂, hu₂, du₂, huc₂⟩ := partner₂ hi2
          have hu12 : u₁ ≠ u₂ := by
            intro e
            rcases huc₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases huc₂ with ⟨h, rfl⟩ | ⟨h, rfl⟩
            · have eb := hF.tree.inj b₁ hb₁ b₂ hb₂ e
              exact hne (Prod.ext h eb)
            · have := hF.tree.inj b₁ hb₁ a₂ ha₂' e; omega
            · have := hF.tree.inj a₁ ha₁' b₂ hb₂ e; omega
            · have ea := hF.tree.inj a₁ ha₁' a₂ ha₂' e
              exact hne (Prod.ext ea h)
          have cl := hF.tree.rim_three hl hl' cub hu₁ hu₂ (by omega) (by omega) hu12
          have hc : slotCount a₁ b₁ a₂ b₂ l = 0 := by simp [slotCount, hi1, hi2]
          refine ⟨fun _ => x, fun _ _ j hj => by omega, fun _ _ w hw => ?_⟩
          rcases cl w hw with hp | h1' | h2'
          · exact Or.inl hp
          · rcases huc₁ with ⟨hla, hu⟩ | ⟨hlb, hu⟩
            · exact Or.inr (Or.inl ⟨hla, h1'.trans hu⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨hlb, h1'.trans hu⟩))
          · rcases huc₂ with ⟨hla, hu⟩ | ⟨hlb, hu⟩
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hla, h2'.trans hu⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hlb, h2'.trans hu⟩))))
        · have flat : ∀ w, G.Adj (f l) w → G.dist x w = 3 → w = u₁ := by
            intro w hw dw
            rcases hu dl dw hw with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
            · have el := hF.tree.inj l hl' a₁ ha₁' e1
              rcases huc₁ with ⟨-, hu⟩ | ⟨hlb, -⟩
              · exact e2.trans hu.symm
              · omega
            · have el := hF.tree.inj l hl' b₁ hb₁ e1
              rcases huc₁ with ⟨hla, -⟩ | ⟨-, hu⟩
              · omega
              · exact e2.trans hu.symm
            · exact (hi2 (Or.inl (hF.tree.inj l hl' a₂ ha₂' e1))).elim
            · exact (hi2 (Or.inr (hF.tree.inj l hl' b₂ hb₂ e1))).elim
          obtain ⟨s, as, ds, cl⟩ := hF.tree.rim_one C.conn hl hl' cub hu₁ (by omega) flat
          have hc : slotCount a₁ b₁ a₂ b₂ l = 1 := by simp [slotCount, hi1, hi2]
          refine ⟨fun _ => s, fun _ _ j hj => ⟨as, ds⟩, fun _ _ w hw => ?_⟩
          rcases cl w hw with hp | hu1' | hs
          · exact Or.inl hp
          · rcases huc₁ with ⟨hla, hu⟩ | ⟨hlb, hu⟩
            · exact Or.inr (Or.inl ⟨hla, hu1'.trans hu⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨hlb, hu1'.trans hu⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨0, by omega, hs⟩))))
      · by_cases hi2 : l = a₂ ∨ l = b₂
        · obtain ⟨u₂, hu₂, du₂, huc₂⟩ := partner₂ hi2
          have flat : ∀ w, G.Adj (f l) w → G.dist x w = 3 → w = u₂ := by
            intro w hw dw
            rcases hu dl dw hw with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
            · exact (hi1 (Or.inl (hF.tree.inj l hl' a₁ ha₁' e1))).elim
            · exact (hi1 (Or.inr (hF.tree.inj l hl' b₁ hb₁ e1))).elim
            · have el := hF.tree.inj l hl' a₂ ha₂' e1
              rcases huc₂ with ⟨-, hu⟩ | ⟨hlb, -⟩
              · exact e2.trans hu.symm
              · omega
            · have el := hF.tree.inj l hl' b₂ hb₂ e1
              rcases huc₂ with ⟨hla, -⟩ | ⟨-, hu⟩
              · omega
              · exact e2.trans hu.symm
          obtain ⟨s, as, ds, cl⟩ := hF.tree.rim_one C.conn hl hl' cub hu₂ (by omega) flat
          have hc : slotCount a₁ b₁ a₂ b₂ l = 1 := by simp [slotCount, hi1, hi2]
          refine ⟨fun _ => s, fun _ _ j hj => ⟨as, ds⟩, fun _ _ w hw => ?_⟩
          rcases cl w hw with hp | hu2' | hs
          · exact Or.inl hp
          · rcases huc₂ with ⟨hla, hu⟩ | ⟨hlb, hu⟩
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hla, hu2'.trans hu⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hlb, hu2'.trans hu⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨0, by omega, hs⟩))))
        · have flat0 : ∀ w, G.Adj (f l) w → G.dist x w ≠ 3 := by
            intro w hw dw
            rcases hu dl dw hw with ⟨e1, -⟩ | ⟨e1, -⟩ | ⟨e1, -⟩ | ⟨e1, -⟩
            · exact hi1 (Or.inl (hF.tree.inj l hl' a₁ ha₁' e1))
            · exact hi1 (Or.inr (hF.tree.inj l hl' b₁ hb₁ e1))
            · exact hi2 (Or.inl (hF.tree.inj l hl' a₂ ha₂' e1))
            · exact hi2 (Or.inr (hF.tree.inj l hl' b₂ hb₂ e1))
          obtain ⟨s, s', as, as', ds, ds', cl⟩ := hF.tree.rim_two C.conn hl hl' cub flat0
          let q : ℕ → V := fun j => if j = 0 then s else s'
          have hc : slotCount a₁ b₁ a₂ b₂ l = 2 := by simp [slotCount, hi1, hi2]
          refine ⟨q, fun _ _ j hj => ?_, fun _ _ w hw => ?_⟩
          · rw [hc] at hj
            interval_cases j
            · exact ⟨as, ds⟩
            · exact ⟨as', ds'⟩
          · rcases cl w hw with hp | hs | hs'
            · exact Or.inl hp
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨0, by omega, by simpa [q] using hs⟩))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨1, by omega, by simpa [q] using hs'⟩))))
    · exact ⟨fun _ => x, fun h1' h2' => (hl ⟨h1', h2'⟩).elim, fun h1' h2' => (hl ⟨h1', h2'⟩).elim⟩
  choose R hRadj hRcl using rim_exists
  let g : ℕ → V := fun k =>
    if k < 22 then f k else
      let s := (freshSlots a₁ b₁ a₂ b₂).getD (k - 22) (10, 0)
      R s.1 s.2
  have hg_tree : ∀ i < 22, g i = f i := fun i hi => by simp [g, hi]
  have hg_rim {l j : ℕ} (hl : 10 ≤ l) (hl' : l < 22) (hj : j < slotCount a₁ b₁ a₂ b₂ l) :
      g (rimLabel a₁ b₁ a₂ b₂ l j) = R l j := by
    have hs : (l, j) ∈ freshSlots a₁ b₁ a₂ b₂ :=
      mem_freshSlots_iff.mpr ⟨hl, hl', by simpa using hj⟩
    unfold rimLabel
    simp [g, List.getD_eq_getElem?_getD, List.getElem?_idxOf hs]
  have hErange : ∀ e ∈ E a₁ b₁ a₂ b₂, e.1 < 42 ∧ e.2 < 42 := by
    intro e he
    change e ∈ tree ++ X a₁ b₁ a₂ b₂ at he
    rcases List.mem_append.mp he with htr | hx
    · obtain ⟨-, h22, hp⟩ := tree_spec e htr
      have hp22 := par_lt e.2 h22
      rw [← hp]
      exact ⟨by omega, by omega⟩
    · simp only [X, List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
      · obtain ⟨l, hl, hx⟩ := List.mem_flatMap.mp hx
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
        have hl' := mem_parents_iff.mp hl
        have hj' := List.mem_range.mp hj
        exact ⟨by omega, rimLabel_lt ha₁ h₁ hb₁ ha₂ h₂ hb₂ hl'.1 hl'.2 hj'⟩
  have hE : ∀ e ∈ E a₁ b₁ a₂ b₂, G.Adj (g e.1) (g e.2) := by
    intro e he
    change e ∈ tree ++ X a₁ b₁ a₂ b₂ at he
    rcases List.mem_append.mp he with htr | hx
    · exact hF.tree.tree_adj hg_tree e htr
    · simp only [X, List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · rw [hg_tree a₁ ha₁', hg_tree b₁ hb₁]; exact hab₁
      · rw [hg_tree a₂ ha₂', hg_tree b₂ hb₂]; exact hab₂
      · obtain ⟨l, hl, hx⟩ := List.mem_flatMap.mp hx
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
        have hl' := mem_parents_iff.mp hl
        have hj' := List.mem_range.mp hj
        rw [hg_tree l hl'.2, hg_rim hl'.1 hl'.2 hj']
        exact (hRadj l hl'.1 hl'.2 j hj').1
  have hCl : ∀ i ∈ cl, ∀ w, G.Adj (g i) w →
      ∃ j, ((i, j) ∈ E a₁ b₁ a₂ b₂ ∨ (j, i) ∈ E a₁ b₁ a₂ b₂) ∧ w = g j := by
    have htreeE : ∀ j < 22, 0 < j → (par j, j) ∈ E a₁ b₁ a₂ b₂ := fun j hj h0 =>
      List.mem_append_left _ (mem_tree j hj h0)
    have closed0 := hF.tree.closed (E := E a₁ b₁ a₂ b₂) hg_tree htreeE
    intro i hi w hw
    simp only [cl, List.mem_range] at hi
    by_cases hi10 : i < 10
    · exact closed0 i hi10 w hw
    have il : 10 ≤ i := by omega
    rw [hg_tree i hi] at hw
    rcases hRcl i il hi w hw with hp | ha1 | hb1 | ha2 | hb2 | ⟨j, hj, rfl⟩
    · exact ⟨par i, Or.inr (htreeE i hi (by omega)), hp.trans (hg_tree _ (par_lt i hi)).symm⟩
    · rcases ha1 with ⟨rfl, hw⟩
      exact ⟨b₁, Or.inl (List.mem_append_right _ (by simp [X])), hw.trans (hg_tree b₁ hb₁).symm⟩
    · rcases hb1 with ⟨rfl, hw⟩
      exact ⟨a₁, Or.inr (List.mem_append_right _ (by simp [X])), hw.trans (hg_tree a₁ ha₁').symm⟩
    · rcases ha2 with ⟨rfl, hw⟩
      exact ⟨b₂, Or.inl (List.mem_append_right _ (by simp [X])), hw.trans (hg_tree b₂ hb₂).symm⟩
    · rcases hb2 with ⟨rfl, hw⟩
      exact ⟨a₂, Or.inr (List.mem_append_right _ (by simp [X])), hw.trans (hg_tree a₂ ha₂').symm⟩
    · exact ⟨rimLabel a₁ b₁ a₂ b₂ i j, Or.inl (List.mem_append_right _ (mem_X il hi hj)),
        (hg_rim il hi hj).symm⟩
  have hfar : ∀ i < 42, i ∉ cl → 4 ≤ G.dist (g 0) (g i) := by
    intro i hi hni
    simp only [cl, List.mem_range, not_lt] at hni
    have hi22 : ¬i < 22 := by omega
    have hg0 : g 0 = x := by rw [hg_tree 0 (by decide), hF.tree.root]
    rw [hg0]
    simp only [g, hi22, ↓reduceIte]
    have hk : i - 22 < (freshSlots a₁ b₁ a₂ b₂).length := by
      rw [length_freshSlots ha₁ h₁ hb₁ ha₂ h₂ hb₂]; omega
    have he := List.getElem?_eq_getElem hk
    have hsd : (freshSlots a₁ b₁ a₂ b₂).getD (i - 22) (10, 0) = (freshSlots a₁ b₁ a₂ b₂)[i - 22] := by
      simp [List.getD_eq_getElem?_getD, he]
    rw [hsd]
    have hs : (freshSlots a₁ b₁ a₂ b₂)[i - 22] ∈ freshSlots a₁ b₁ a₂ b₂ := List.getElem_mem hk
    obtain ⟨hl1, hl2, hj⟩ := mem_freshSlots_iff.mp hs
    rw [(hRadj _ hl1 hl2 _ hj).2]
  have hRim : ∀ l, 10 ≤ l → l < 22 → ∀ w, G.Adj (f l) w → G.dist x w = 4 →
      ∃ j, j < slotCount a₁ b₁ a₂ b₂ l ∧ w = g (rimLabel a₁ b₁ a₂ b₂ l j) := by
    intro l hl hl' w hw dw
    rcases hRcl l hl hl' w hw with hp | ha1 | hb1 | ha2 | hb2 | ⟨j, hj, rfl⟩
    · have dp := (hF.tree.dists_three hl hl').2.1; rw [hp, dp] at dw; omega
    · rcases ha1 with ⟨rfl, rfl⟩; rw [db₁] at dw; omega
    · rcases hb1 with ⟨rfl, rfl⟩; rw [da₁] at dw; omega
    · rcases ha2 with ⟨rfl, rfl⟩; rw [db₂] at dw; omega
    · rcases hb2 with ⟨rfl, rfl⟩; rw [da₂] at dw; omega
    · exact ⟨j, hj, (hg_rim hl hl' hj).symm⟩
  exact ⟨g, hg_tree, hErange, hE, hCl, hRim, hfar⟩

end MathProofs.ErdosGyarfas.DiameterFour.SingleHub42H
