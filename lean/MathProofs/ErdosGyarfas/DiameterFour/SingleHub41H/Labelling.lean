import MathProofs.ErdosGyarfas.DiameterFour.SingleHub41H.Chart
import MathProofs.ErdosGyarfas.DiameterFour.SingleHub42H.Labelling

/-!
# A single hub at order 41, two horizontal edges and one fold: chart labelling

Given a far-root tree with `horiz₃ = 4` (two distinct horizontal edges `(a₁, b₁)` and `(a₂, b₂)`)
and a fold `r` adjacent to `f 18` and `f 20`:

* `feasible_of_fold`: neither `18` nor `20` can be incident to both horizontal edges, since each
  is cubic and already has a layer-two parent and the layer-four neighbour `r`;
* `exists_labels`: constructs the chart labelling `g : ℕ → V` of `SingleHub41H.E a₁ b₁ a₂ b₂` on
  `0, …, 40`.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.SingleHub41H

open SimpleGraph Finset RootedTree SingleHubFar

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem cubic_tree {h x : V} {f : ℕ → V} (C : SingleHubCore.Core G h)
    (hF : FarTree G h x f) {l : ℕ} (hl : l < 22) : G.degree (f l) = 3 := by
  apply C.cubic
  apply C.ne_of_far hF.far
  rw [hF.tree.dist l hl]
  exact lay_le_three l hl

/-- A cubic vertex of layer three with a rim neighbour `r` cannot meet both horizontal edges. -/
private theorem slotCount_pos_of_rim {h x : V} {f : ℕ → V} (C : SingleHubCore.Core G h)
    (hF : FarTree G h x f) {a₁ b₁ a₂ b₂ l : ℕ}
    (ha₁ : 10 ≤ a₁) (h₁ : a₁ < b₁) (hb₁ : b₁ < 22)
    (ha₂ : 10 ≤ a₂) (h₂ : a₂ < b₂) (hb₂ : b₂ < 22) (hne : (a₁, b₁) ≠ (a₂, b₂))
    (hab₁ : G.Adj (f a₁) (f b₁)) (hab₂ : G.Adj (f a₂) (f b₂))
    (hl : 10 ≤ l) (hl' : l < 22) {r : V} (dr : G.dist x r = 4) (alr : G.Adj (f l) r) :
    1 ≤ slotCount a₁ b₁ a₂ b₂ l := by
  by_contra h0
  have hi1 : l = a₁ ∨ l = b₁ := by unfold slotCount at h0; split_ifs at h0 <;> omega
  have hi2 : l = a₂ ∨ l = b₂ := by unfold slotCount at h0; split_ifs at h0 <;> omega
  have ha₁' : a₁ < 22 := by omega
  have ha₂' : a₂ < 22 := by omega
  have da₁ : G.dist x (f a₁) = 3 := (hF.tree.dists_three ha₁ ha₁').1
  have db₁ : G.dist x (f b₁) = 3 := (hF.tree.dists_three (by omega) hb₁).1
  have da₂ : G.dist x (f a₂) = 3 := (hF.tree.dists_three ha₂ ha₂').1
  have db₂ : G.dist x (f b₂) = 3 := (hF.tree.dists_three (by omega) hb₂).1
  have p1 : ∃ u₁, G.Adj (f l) u₁ ∧ G.dist x u₁ = 3 ∧
      ((l = a₁ ∧ u₁ = f b₁) ∨ (l = b₁ ∧ u₁ = f a₁)) := by
    rcases hi1 with rfl | rfl
    · exact ⟨f b₁, hab₁, db₁, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨f a₁, hab₁.symm, da₁, Or.inr ⟨rfl, rfl⟩⟩
  have p2 : ∃ u₂, G.Adj (f l) u₂ ∧ G.dist x u₂ = 3 ∧
      ((l = a₂ ∧ u₂ = f b₂) ∨ (l = b₂ ∧ u₂ = f a₂)) := by
    rcases hi2 with rfl | rfl
    · exact ⟨f b₂, hab₂, db₂, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨f a₂, hab₂.symm, da₂, Or.inr ⟨rfl, rfl⟩⟩
  obtain ⟨u₁, hu₁, du₁, huc₁⟩ := p1
  obtain ⟨u₂, hu₂, du₂, huc₂⟩ := p2
  have hu12 : u₁ ≠ u₂ := by
    intro e
    rcases huc₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases huc₂ with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · exact hne (Prod.ext h (hF.tree.inj b₁ hb₁ b₂ hb₂ e))
    · have := hF.tree.inj b₁ hb₁ a₂ ha₂' e; omega
    · have := hF.tree.inj a₁ ha₁' b₂ hb₂ e; omega
    · exact hne (Prod.ext (hF.tree.inj a₁ ha₁' a₂ ha₂' e) h)
  have cl3 := hF.tree.rim_three hl hl' (cubic_tree C hF hl') hu₁ hu₂ (by omega) (by omega) hu12
  rcases cl3 r alr with hp | h1' | h2'
  · have := (hF.tree.dists_three hl hl').2.1; rw [hp] at dr; omega
  · rw [h1'] at dr; omega
  · rw [h2'] at dr; omega

/-- A fold below `18` and `20` forces `Feasible a₁ b₁ a₂ b₂`. -/
theorem feasible_of_fold {h x : V} {f : ℕ → V} (C : SingleHubCore.Core G h)
    (hF : FarTree G h x f) {a₁ b₁ a₂ b₂ : ℕ}
    (ha₁ : 10 ≤ a₁) (h₁ : a₁ < b₁) (hb₁ : b₁ < 22)
    (ha₂ : 10 ≤ a₂) (h₂ : a₂ < b₂) (hb₂ : b₂ < 22) (hne : (a₁, b₁) ≠ (a₂, b₂))
    (hab₁ : G.Adj (f a₁) (f b₁)) (hab₂ : G.Adj (f a₂) (f b₂))
    {r : V} (dr : G.dist x r = 4) (hr18 : G.Adj r (f 18)) (hr20 : G.Adj r (f 20)) :
    Feasible a₁ b₁ a₂ b₂ :=
  ⟨slotCount_pos_of_rim C hF ha₁ h₁ hb₁ ha₂ h₂ hb₂ hne hab₁ hab₂ (by decide) (by decide) dr hr18.symm,
   slotCount_pos_of_rim C hF ha₁ h₁ hb₁ ha₂ h₂ hb₂ hne hab₁ hab₂ (by decide) (by decide) dr hr20.symm⟩

/-- Label the order-41 chart `E a₁ b₁ a₂ b₂` at a far-root tree with two distinct horizontal edges
`(a₁, b₁)` and `(a₂, b₂)`, `horiz₃ = 4`, and a fold `r` below `18` and `20`. -/
theorem exists_labels {h x : V} {f : ℕ → V} (C : SingleHubCore.Core G h)
    (hF : FarTree G h x f) (h4 : horiz G x 3 = 4)
    {a₁ b₁ a₂ b₂ : ℕ} (ha₁ : 10 ≤ a₁) (h₁ : a₁ < b₁) (hb₁ : b₁ < 22)
    (ha₂ : 10 ≤ a₂) (h₂ : a₂ < b₂) (hb₂ : b₂ < 22) (hne : (a₁, b₁) ≠ (a₂, b₂))
    (hab₁ : G.Adj (f a₁) (f b₁)) (hab₂ : G.Adj (f a₂) (f b₂))
    {r : V} (dr : G.dist x r = 4) (hr18 : G.Adj r (f 18)) (hr20 : G.Adj r (f 20)) :
    Feasible a₁ b₁ a₂ b₂ ∧
      ∃ g : ℕ → V, (∀ i < 22, g i = f i) ∧
        (∀ e ∈ E a₁ b₁ a₂ b₂, e.1 < 41 ∧ e.2 < 41) ∧
        (∀ e ∈ E a₁ b₁ a₂ b₂, G.Adj (g e.1) (g e.2)) ∧
        (∀ i ∈ cl, ∀ w, G.Adj (g i) w →
          ∃ j, ((i, j) ∈ E a₁ b₁ a₂ b₂ ∨ (j, i) ∈ E a₁ b₁ a₂ b₂) ∧ w = g j) ∧
        (∀ l, 10 ≤ l → l < 22 → ∀ w, G.Adj (f l) w → G.dist x w = 4 →
          ∃ j, j < slotCount a₁ b₁ a₂ b₂ l ∧ w = g (rimLabel a₁ b₁ a₂ b₂ l j)) ∧
        (∀ i < 41, i ∉ cl → 4 ≤ G.dist (g 0) (g i)) := by
  classical
  have hfeas := feasible_of_fold C hF ha₁ h₁ hb₁ ha₂ h₂ hb₂ hne hab₁ hab₂ dr hr18 hr20
  refine ⟨hfeas, ?_⟩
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
    fun hc hd hcd =>
      SingleHub42H.unique_two_horizontal hF.tree ha₁ h₁ hb₁ ha₂ h₂ hb₂ hne hab₁ hab₂ h4 hc hd hcd
  have partner₁ : ∀ {l : ℕ}, l = a₁ ∨ l = b₁ → ∃ u, G.Adj (f l) u ∧ G.dist x u = 3 ∧
      ((l = a₁ ∧ u = f b₁) ∨ (l = b₁ ∧ u = f a₁)) := by
    intro l hl; rcases hl with rfl | rfl
    · exact ⟨f b₁, hab₁, db₁, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨f a₁, hab₁.symm, da₁, Or.inr ⟨rfl, rfl⟩⟩
  have partner₂ : ∀ {l : ℕ}, l = a₂ ∨ l = b₂ → ∃ u, G.Adj (f l) u ∧ G.dist x u = 3 ∧
      ((l = a₂ ∧ u = f b₂) ∨ (l = b₂ ∧ u = f a₂)) := by
    intro l hl; rcases hl with rfl | rfl
    · exact ⟨f b₂, hab₂, db₂, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨f a₂, hab₂.symm, da₂, Or.inr ⟨rfl, rfl⟩⟩
  have rim_exists (l : ℕ) : ∃ q : ℕ → V,
      (10 ≤ l → l < 22 → ∀ j < slotCount a₁ b₁ a₂ b₂ l,
        G.Adj (f l) (q j) ∧ G.dist x (q j) = 4) ∧
      (10 ≤ l → l < 22 → ∀ w, G.Adj (f l) w →
        w = f (par l) ∨ (l = a₁ ∧ w = f b₁) ∨ (l = b₁ ∧ w = f a₁) ∨
          (l = a₂ ∧ w = f b₂) ∨ (l = b₂ ∧ w = f a₂) ∨
          ∃ j < slotCount a₁ b₁ a₂ b₂ l, w = q j) ∧
      ((l = 18 ∨ l = 20) → q 0 = r) := by
    by_cases hl : 10 ≤ l ∧ l < 22
    · rcases hl with ⟨hl, hl'⟩
      have cub := cubic_tree C hF hl'
      have dl : G.dist x (f l) = 3 := (hF.tree.dists_three hl hl').1
      by_cases hi1 : l = a₁ ∨ l = b₁
      · obtain ⟨u₁, hu₁, du₁, huc₁⟩ := partner₁ hi1
        by_cases hi2 : l = a₂ ∨ l = b₂
        · obtain ⟨u₂, hu₂, du₂, huc₂⟩ := partner₂ hi2
          have hnf : ¬(l = 18 ∨ l = 20) := by
            rintro (rfl | rfl)
            · have := hfeas.1; unfold slotCount at this; simp [hi1, hi2] at this
            · have := hfeas.2; unfold slotCount at this; simp [hi1, hi2] at this
          have hu12 : u₁ ≠ u₂ := by
            intro e
            rcases huc₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases huc₂ with ⟨h, rfl⟩ | ⟨h, rfl⟩
            · exact hne (Prod.ext h (hF.tree.inj b₁ hb₁ b₂ hb₂ e))
            · have := hF.tree.inj b₁ hb₁ a₂ ha₂' e; omega
            · have := hF.tree.inj a₁ ha₁' b₂ hb₂ e; omega
            · exact hne (Prod.ext (hF.tree.inj a₁ ha₁' a₂ ha₂' e) h)
          have cl3 := hF.tree.rim_three hl hl' cub hu₁ hu₂ (by omega) (by omega) hu12
          have hc : slotCount a₁ b₁ a₂ b₂ l = 0 := by simp [slotCount, hi1, hi2]
          refine ⟨fun _ => r, fun _ _ j hj => by omega, fun _ _ w hw => ?_, fun h => (hnf h).elim⟩
          rcases cl3 w hw with hp | h1' | h2'
          · exact Or.inl hp
          · rcases huc₁ with ⟨hla, hu'⟩ | ⟨hlb, hu'⟩
            · exact Or.inr (Or.inl ⟨hla, h1'.trans hu'⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨hlb, h1'.trans hu'⟩))
          · rcases huc₂ with ⟨hla, hu'⟩ | ⟨hlb, hu'⟩
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hla, h2'.trans hu'⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hlb, h2'.trans hu'⟩))))
        · have flat : ∀ w, G.Adj (f l) w → G.dist x w = 3 → w = u₁ := by
            intro w hw dw
            rcases hu dl dw hw with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
            · have el := hF.tree.inj l hl' a₁ ha₁' e1
              rcases huc₁ with ⟨-, hu'⟩ | ⟨hlb, -⟩
              · exact e2.trans hu'.symm
              · omega
            · have el := hF.tree.inj l hl' b₁ hb₁ e1
              rcases huc₁ with ⟨hla, -⟩ | ⟨-, hu'⟩
              · omega
              · exact e2.trans hu'.symm
            · exact (hi2 (Or.inl (hF.tree.inj l hl' a₂ ha₂' e1))).elim
            · exact (hi2 (Or.inr (hF.tree.inj l hl' b₂ hb₂ e1))).elim
          obtain ⟨s, as, ds, cl1⟩ := hF.tree.rim_one C.conn hl hl' cub hu₁ (by omega) flat
          have hc : slotCount a₁ b₁ a₂ b₂ l = 1 := by simp [slotCount, hi1, hi2]
          have hsr : (l = 18 ∨ l = 20) → s = r := by
            intro hf
            have alr : G.Adj (f l) r := by
              rcases hf with rfl | rfl; exact hr18.symm; exact hr20.symm
            rcases cl1 r alr with hp | hu' | hr'
            · have := (hF.tree.dists_three hl hl').2.1; rw [hp] at dr; omega
            · rw [hu'] at dr; omega
            · exact hr'.symm
          refine ⟨fun _ => s, fun _ _ j hj => ⟨as, ds⟩, fun _ _ w hw => ?_, hsr⟩
          rcases cl1 w hw with hp | hu1' | hs
          · exact Or.inl hp
          · rcases huc₁ with ⟨hla, hu'⟩ | ⟨hlb, hu'⟩
            · exact Or.inr (Or.inl ⟨hla, hu1'.trans hu'⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨hlb, hu1'.trans hu'⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨0, by omega, hs⟩))))
      · by_cases hi2 : l = a₂ ∨ l = b₂
        · obtain ⟨u₂, hu₂, du₂, huc₂⟩ := partner₂ hi2
          have flat : ∀ w, G.Adj (f l) w → G.dist x w = 3 → w = u₂ := by
            intro w hw dw
            rcases hu dl dw hw with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
            · exact (hi1 (Or.inl (hF.tree.inj l hl' a₁ ha₁' e1))).elim
            · exact (hi1 (Or.inr (hF.tree.inj l hl' b₁ hb₁ e1))).elim
            · have el := hF.tree.inj l hl' a₂ ha₂' e1
              rcases huc₂ with ⟨-, hu'⟩ | ⟨hlb, -⟩
              · exact e2.trans hu'.symm
              · omega
            · have el := hF.tree.inj l hl' b₂ hb₂ e1
              rcases huc₂ with ⟨hla, -⟩ | ⟨-, hu'⟩
              · omega
              · exact e2.trans hu'.symm
          obtain ⟨s, as, ds, cl1⟩ := hF.tree.rim_one C.conn hl hl' cub hu₂ (by omega) flat
          have hc : slotCount a₁ b₁ a₂ b₂ l = 1 := by simp [slotCount, hi1, hi2]
          have hsr : (l = 18 ∨ l = 20) → s = r := by
            intro hf
            have alr : G.Adj (f l) r := by
              rcases hf with rfl | rfl; exact hr18.symm; exact hr20.symm
            rcases cl1 r alr with hp | hu' | hr'
            · have := (hF.tree.dists_three hl hl').2.1; rw [hp] at dr; omega
            · rw [hu'] at dr; omega
            · exact hr'.symm
          refine ⟨fun _ => s, fun _ _ j hj => ⟨as, ds⟩, fun _ _ w hw => ?_, hsr⟩
          rcases cl1 w hw with hp | hu2' | hs
          · exact Or.inl hp
          · rcases huc₂ with ⟨hla, hu'⟩ | ⟨hlb, hu'⟩
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hla, hu2'.trans hu'⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hlb, hu2'.trans hu'⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨0, by omega, hs⟩))))
        · have flat0 : ∀ w, G.Adj (f l) w → G.dist x w ≠ 3 := by
            intro w hw dw
            rcases hu dl dw hw with ⟨e1, -⟩ | ⟨e1, -⟩ | ⟨e1, -⟩ | ⟨e1, -⟩
            · exact hi1 (Or.inl (hF.tree.inj l hl' a₁ ha₁' e1))
            · exact hi1 (Or.inr (hF.tree.inj l hl' b₁ hb₁ e1))
            · exact hi2 (Or.inl (hF.tree.inj l hl' a₂ ha₂' e1))
            · exact hi2 (Or.inr (hF.tree.inj l hl' b₂ hb₂ e1))
          obtain ⟨s, s', as, as', ds, ds', cl2⟩ := hF.tree.rim_two C.conn hl hl' cub flat0
          have hc : slotCount a₁ b₁ a₂ b₂ l = 2 := by simp [slotCount, hi1, hi2]
          by_cases hfold : l = 18 ∨ l = 20
          · have alr : G.Adj (f l) r := by
              rcases hfold with rfl | rfl; exact hr18.symm; exact hr20.symm
            have hrin : r = s ∨ r = s' := by
              rcases cl2 r alr with hp | hs | hs'
              · have := (hF.tree.dists_three hl hl').2.1; rw [hp] at dr; omega
              · exact Or.inl hs
              · exact Or.inr hs'
            rcases hrin with rfl | rfl
            · refine ⟨fun j => if j = 0 then r else s', fun _ _ j hj => ?_, fun _ _ w hw => ?_,
                fun _ => rfl⟩
              · rw [hc] at hj; interval_cases j; exact ⟨as, ds⟩; exact ⟨as', ds'⟩
              · rcases cl2 w hw with hp | hs | hs'
                · exact Or.inl hp
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨0, by omega, by simpa using hs⟩))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨1, by omega, by simpa using hs'⟩))))
            · refine ⟨fun j => if j = 0 then r else s, fun _ _ j hj => ?_, fun _ _ w hw => ?_,
                fun _ => rfl⟩
              · rw [hc] at hj; interval_cases j; exact ⟨as', ds'⟩; exact ⟨as, ds⟩
              · rcases cl2 w hw with hp | hs | hs'
                · exact Or.inl hp
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨1, by omega, by simpa using hs⟩))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨0, by omega, by simpa using hs'⟩))))
          · refine ⟨fun j => if j = 0 then s else s', fun _ _ j hj => ?_, fun _ _ w hw => ?_,
              fun h => (hfold h).elim⟩
            · rw [hc] at hj; interval_cases j; exact ⟨as, ds⟩; exact ⟨as', ds'⟩
            · rcases cl2 w hw with hp | hs | hs'
              · exact Or.inl hp
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨0, by omega, by simpa using hs⟩))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨1, by omega, by simpa using hs'⟩))))
    · exact ⟨fun _ => r, fun h1' h2' => (hl ⟨h1', h2'⟩).elim,
        fun h1' h2' => (hl ⟨h1', h2'⟩).elim, fun _ => rfl⟩
  choose R hRadj hRcl hRfold using rim_exists
  have hR18 : R 18 0 = r := hRfold 18 (Or.inl rfl)
  have hR20 : R 20 0 = r := hRfold 20 (Or.inr rfl)
  let g : ℕ → V := fun k =>
    if k < 22 then f k else
      let s := (freshSlots a₁ b₁ a₂ b₂).getD (k - 22) (18, 0)
      R s.1 s.2
  have hg_tree : ∀ i < 22, g i = f i := fun i hi => by simp [g, hi]
  have hg_source {s : ℕ × ℕ} (hs : s ∈ freshSlots a₁ b₁ a₂ b₂) :
      g (22 + (freshSlots a₁ b₁ a₂ b₂).idxOf s) = R s.1 s.2 := by
    simp [g, List.getD_eq_getElem?_getD, List.getElem?_idxOf hs]
  have hg_rim {l j : ℕ} (hl : 10 ≤ l) (hl' : l < 22) (hj : j < slotCount a₁ b₁ a₂ b₂ l) :
      g (rimLabel a₁ b₁ a₂ b₂ l j) = R l j := by
    have hs := rimSource_mem hfeas hl hl' hj
    unfold rimLabel
    rw [hg_source hs]
    by_cases hre : l = 20 ∧ j = 0
    · rcases hre with ⟨rfl, rfl⟩
      change R 18 0 = R 20 0
      rw [hR18, hR20]
    · simp [rimSource, hre]
  have hErange : ∀ e ∈ E a₁ b₁ a₂ b₂, e.1 < 41 ∧ e.2 < 41 := by
    intro e he
    change e ∈ tree ++ X a₁ b₁ a₂ b₂ at he
    rcases List.mem_append.mp he with htr | hx
    · obtain ⟨-, h22, hp⟩ := tree_spec e htr
      have hp22 := par_lt e.2 h22; rw [← hp]; exact ⟨by omega, by omega⟩
    · simp only [X, List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
      · obtain ⟨l, hl, hx⟩ := List.mem_flatMap.mp hx
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
        have hl' := mem_parents_iff.mp hl
        have hj' := List.mem_range.mp hj
        exact ⟨by omega, rimLabel_lt ha₁ h₁ hb₁ ha₂ h₂ hb₂ hfeas hl'.1 hl'.2 hj'⟩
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
  have hfar : ∀ i < 41, i ∉ cl → 4 ≤ G.dist (g 0) (g i) := by
    intro i hi hni
    simp only [cl, List.mem_range, not_lt] at hni
    have hi22 : ¬i < 22 := by omega
    have hg0 : g 0 = x := by rw [hg_tree 0 (by decide), hF.tree.root]
    rw [hg0]
    simp only [g, hi22, ↓reduceIte]
    have hk : i - 22 < (freshSlots a₁ b₁ a₂ b₂).length := by
      rw [length_freshSlots ha₁ h₁ hb₁ ha₂ h₂ hb₂ hfeas]; omega
    have he := List.getElem?_eq_getElem hk
    have hsd : (freshSlots a₁ b₁ a₂ b₂).getD (i - 22) (18, 0) =
        (freshSlots a₁ b₁ a₂ b₂)[i - 22] := by simp [List.getD_eq_getElem?_getD, he]
    rw [hsd]
    have hs : (freshSlots a₁ b₁ a₂ b₂)[i - 22] ∈ freshSlots a₁ b₁ a₂ b₂ := List.getElem_mem hk
    rcases hpair : (freshSlots a₁ b₁ a₂ b₂)[i - 22] with ⟨l', j'⟩
    rw [hpair] at hs
    obtain ⟨hl1, hl2, hj, -⟩ := mem_freshSlots_iff.mp hs
    rw [(hRadj l' hl1 hl2 j' hj).2]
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

end MathProofs.ErdosGyarfas.DiameterFour.SingleHub41H
