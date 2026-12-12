import MathProofs.ErdosGyarfas.DiameterFour.SingleHub42F.Chart
import MathProofs.ErdosGyarfas.DiameterFour.SingleHubRim

/-!
# A single hub at order 42, one horizontal edge and two folds: chart labelling

Given a tight far root `x` with one horizontal edge `(a, b)` inside layer three (`horiz₃ = 2`)
and two distinct folds `r₁, r₂` of type `t ∈ {1, 2}`:

* `t = 1`: `r₁` below `{18, 20}` and `r₂` below `{18, 21}`;
* `t = 2`: `r₁` below `{18, 20}` and `r₂` below `{19, 20}`,

we show first that `Feasible t a b` holds (the vertex parenting both folds has no free degree for
a horizontal edge), and then construct a chart labelling `g : ℕ → V` of `SingleHub42F.E t a b`
agreeing with the rooted tree on `0, …, 21` and assigning the rim slots `22, …, 41`.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.SingleHub42F

open SimpleGraph Finset RootedTree SingleHubFar

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Every vertex represented in the rooted tree of a far root is cubic. -/
theorem cubic_tree {h x : V} {f : ℕ → V} (C : SingleHubCore.Core G h) (hF : FarTree G h x f)
    {l : ℕ} (hl : l < 22) : G.degree (f l) = 3 := by
  apply C.cubic
  apply C.ne_of_far hF.far
  rw [hF.tree.dist l hl]
  exact lay_le_three l hl

/-- A cubic vertex of layer three that parents two distinct folds cannot meet an edge inside
layer three. -/
private theorem not_adj_three_of_two_folds {h x : V} {f : ℕ → V} (C : SingleHubCore.Core G h)
    (hF : FarTree G h x f) {l : ℕ} (hl : 10 ≤ l) (hl' : l < 22) {r₁ r₂ : V}
    (dr₁ : G.dist x r₁ = 4) (dr₂ : G.dist x r₂ = 4) (hr : r₁ ≠ r₂)
    (h1 : G.Adj (f l) r₁) (h2 : G.Adj (f l) r₂) {w : V} (hw : G.Adj (f l) w)
    (dw : G.dist x w = 3) : False := by
  have cl := hF.tree.rim_three hl hl' (cubic_tree C hF hl') h1 h2 (by omega) (by omega) hr w hw
  have dp := (hF.tree.dists_three hl hl').2.1
  rcases cl with rfl | rfl | rfl <;> omega

/-- The horizontal edge cannot meet the vertex that parents both folds of type `t`. -/
theorem feasible_of_folds {h x : V} {f : ℕ → V} (C : SingleHubCore.Core G h)
    (hF : FarTree G h x f) {t a b : ℕ} {r₁ r₂ : V}
    (dr₁ : G.dist x r₁ = 4) (dr₂ : G.dist x r₂ = 4) (hr : r₁ ≠ r₂)
    (hr1_18 : G.Adj r₁ (f 18)) (hr1_20 : G.Adj r₁ (f 20))
    (hr2_spec : (t = 1 → G.Adj r₂ (f 18) ∧ G.Adj r₂ (f 21)) ∧
      (t = 2 → G.Adj r₂ (f 19) ∧ G.Adj r₂ (f 20)))
    (ha : 10 ≤ a) (hab : a < b) (hb : b < 22) (habadj : G.Adj (f a) (f b)) :
    Feasible t a b := by
  have da : G.dist x (f a) = 3 := (hF.tree.dists_three ha (by omega)).1
  have db : G.dist x (f b) = 3 := (hF.tree.dists_three (by omega) hb).1
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · have h218 := (hr2_spec.1 ht).1
    refine ⟨fun e => ?_, fun e => ?_⟩
    · subst e
      exact not_adj_three_of_two_folds C hF (by decide) (by decide) dr₁ dr₂ hr hr1_18.symm
        h218.symm habadj db
    · subst e
      exact not_adj_three_of_two_folds C hF (by decide) (by decide) dr₁ dr₂ hr hr1_18.symm
        h218.symm habadj.symm da
  · have h220 := (hr2_spec.2 ht).2
    refine ⟨fun e => ?_, fun e => ?_⟩
    · subst e
      exact not_adj_three_of_two_folds C hF (by decide) (by decide) dr₁ dr₂ hr hr1_20.symm
        h220.symm habadj db
    · subst e
      exact not_adj_three_of_two_folds C hF (by decide) (by decide) dr₁ dr₂ hr hr1_20.symm
        h220.symm habadj.symm da

/-- Rim slots for a layer-three parent with two pinned folds (so it cannot meet `(a, b)`). -/
private theorem rim_of_two_folds {h x : V} {f : ℕ → V} (C : SingleHubCore.Core G h)
    (hF : FarTree G h x f) {a b l : ℕ} (hl : 10 ≤ l) (hl' : l < 22)
    (hla : l ≠ a) (hlb : l ≠ b) {r₁ r₂ : V}
    (dr₁ : G.dist x r₁ = 4) (dr₂ : G.dist x r₂ = 4) (hr : r₁ ≠ r₂)
    (h1 : G.Adj (f l) r₁) (h2 : G.Adj (f l) r₂) :
    ∃ q : ℕ → V,
      (∀ j < slotCount a b l, G.Adj (f l) (q j) ∧ G.dist x (q j) = 4) ∧
      (∀ w, G.Adj (f l) w → w = f (par l) ∨ (l = a ∧ w = f b) ∨ (l = b ∧ w = f a) ∨
        ∃ j < slotCount a b l, w = q j) ∧
      q 0 = r₁ ∧ q 1 = r₂ := by
  have hc : slotCount a b l = 2 := by simp [slotCount, hla, hlb]
  have cl := hF.tree.rim_three hl hl' (cubic_tree C hF hl') h1 h2 (by omega) (by omega) hr
  let q : ℕ → V := fun j => if j = 0 then r₁ else r₂
  refine ⟨q, ?_, ?_, rfl, rfl⟩
  · intro j hj
    rw [hc] at hj
    interval_cases j
    · exact ⟨h1, dr₁⟩
    · exact ⟨h2, dr₂⟩
  · intro w hw
    rcases cl w hw with hp | hr1' | hr2'
    · exact Or.inl hp
    · exact Or.inr (Or.inr (Or.inr ⟨0, by omega, by simpa [q] using hr1'⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨1, by omega, by simpa [q] using hr2'⟩))

/-- Rim slots for a layer-three parent with one pinned fold `r`. -/
private theorem rim_of_one_fold {h x : V} {f : ℕ → V} (C : SingleHubCore.Core G h)
    (hF : FarTree G h x f) {a b l : ℕ} (ha' : a < 22) (hb : b < 22)
    (hl : 10 ≤ l) (hl' : l < 22)
    (hor : ∀ {c d : V}, G.dist x c = 3 → G.dist x d = 3 → G.Adj c d → c = f a ∨ c = f b)
    (hor_nbr : l = a ∨ l = b → ∃ u, G.Adj (f l) u ∧ G.dist x u = 3 ∧
      (∀ w, G.Adj (f l) w → G.dist x w = 3 → w = u) ∧
      ((l = a ∧ u = f b) ∨ (l = b ∧ u = f a)))
    {r : V} (dr : G.dist x r = 4) (hfr : G.Adj (f l) r) :
    ∃ q : ℕ → V,
      (∀ j < slotCount a b l, G.Adj (f l) (q j) ∧ G.dist x (q j) = 4) ∧
      (∀ w, G.Adj (f l) w → w = f (par l) ∨ (l = a ∧ w = f b) ∨ (l = b ∧ w = f a) ∨
        ∃ j < slotCount a b l, w = q j) ∧
      q 0 = r := by
  have cub := cubic_tree C hF hl'
  by_cases hhor : l = a ∨ l = b
  · obtain ⟨u, hlu, du, -, huc⟩ := hor_nbr hhor
    have hru : r ≠ u := by intro e; rw [e, du] at dr; omega
    have cl := hF.tree.rim_three hl hl' cub hfr hlu (by omega) (by omega) hru
    have hc : slotCount a b l = 1 := by simp [slotCount, hhor]
    refine ⟨fun _ => r, ?_, ?_, rfl⟩
    · intro j hj
      exact ⟨hfr, dr⟩
    · intro w hw
      rcases cl w hw with hp | hr' | hu'
      · exact Or.inl hp
      · exact Or.inr (Or.inr (Or.inr ⟨0, by omega, hr'⟩))
      · rcases huc with ⟨hla, hu⟩ | ⟨hlb, hu⟩
        · exact Or.inr (Or.inl ⟨hla, hu'.trans hu⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨hlb, hu'.trans hu⟩))
  · have hla : l ≠ a := fun e => hhor (Or.inl e)
    have hlb : l ≠ b := fun e => hhor (Or.inr e)
    have flat0 := hF.tree.flat_of_hor hor ha' hb hl hl' hla hlb
    have flat : ∀ w, G.Adj (f l) w → G.dist x w = 3 → w = r :=
      fun w hw hd => (flat0 w hw hd).elim
    obtain ⟨s, as, ds, cl⟩ := hF.tree.rim_one C.conn hl hl' cub hfr (by omega) flat
    let q : ℕ → V := fun j => if j = 0 then r else s
    have hc : slotCount a b l = 2 := by simp [slotCount, hhor]
    refine ⟨q, ?_, ?_, rfl⟩
    · intro j hj
      rw [hc] at hj
      interval_cases j
      · exact ⟨hfr, dr⟩
      · exact ⟨as, ds⟩
    · intro w hw
      rcases cl w hw with hp | hr' | hs
      · exact Or.inl hp
      · exact Or.inr (Or.inr (Or.inr ⟨0, by omega, by simpa [q] using hr'⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨1, by omega, by simpa [q] using hs⟩))

/-- Rim slots for a layer-three parent with no pinned fold. -/
private theorem rim_of_no_fold {h x : V} {f : ℕ → V} (C : SingleHubCore.Core G h)
    (hF : FarTree G h x f) {a b l : ℕ} (ha' : a < 22) (hb : b < 22)
    (hl : 10 ≤ l) (hl' : l < 22)
    (hor : ∀ {c d : V}, G.dist x c = 3 → G.dist x d = 3 → G.Adj c d → c = f a ∨ c = f b)
    (hor_nbr : l = a ∨ l = b → ∃ u, G.Adj (f l) u ∧ G.dist x u = 3 ∧
      (∀ w, G.Adj (f l) w → G.dist x w = 3 → w = u) ∧
      ((l = a ∧ u = f b) ∨ (l = b ∧ u = f a))) :
    ∃ q : ℕ → V,
      (∀ j < slotCount a b l, G.Adj (f l) (q j) ∧ G.dist x (q j) = 4) ∧
      (∀ w, G.Adj (f l) w → w = f (par l) ∨ (l = a ∧ w = f b) ∨ (l = b ∧ w = f a) ∨
        ∃ j < slotCount a b l, w = q j) := by
  have cub := cubic_tree C hF hl'
  by_cases hhor : l = a ∨ l = b
  · obtain ⟨u, hlu, du, flatu, huc⟩ := hor_nbr hhor
    obtain ⟨s, as, ds, cl⟩ := hF.tree.rim_one C.conn hl hl' cub hlu (by omega) flatu
    have hc : slotCount a b l = 1 := by simp [slotCount, hhor]
    refine ⟨fun _ => s, ?_, ?_⟩
    · intro j hj
      exact ⟨as, ds⟩
    · intro w hw
      rcases cl w hw with hp | hu' | hs
      · exact Or.inl hp
      · rcases huc with ⟨hla, hu⟩ | ⟨hlb, hu⟩
        · exact Or.inr (Or.inl ⟨hla, hu'.trans hu⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨hlb, hu'.trans hu⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨0, by omega, hs⟩))
  · have hla : l ≠ a := fun e => hhor (Or.inl e)
    have hlb : l ≠ b := fun e => hhor (Or.inr e)
    have flat0 := hF.tree.flat_of_hor hor ha' hb hl hl' hla hlb
    obtain ⟨s, s', as, as', ds, ds', cl⟩ := hF.tree.rim_two C.conn hl hl' cub flat0
    let q : ℕ → V := fun j => if j = 0 then s else s'
    have hc : slotCount a b l = 2 := by simp [slotCount, hhor]
    refine ⟨q, ?_, ?_⟩
    · intro j hj
      rw [hc] at hj
      interval_cases j
      · exact ⟨as, ds⟩
      · exact ⟨as', ds'⟩
    · intro w hw
      rcases cl w hw with hp | hs | hs'
      · exact Or.inl hp
      · exact Or.inr (Or.inr (Or.inr ⟨0, by omega, by simpa [q] using hs⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨1, by omega, by simpa [q] using hs'⟩))

/-- Label the order-42 chart `E t a b` at a far-root tree with one horizontal edge `(a, b)` and
two folds of type `t ∈ {1, 2}`. -/
theorem exists_labels {h x : V} {f : ℕ → V} (C : SingleHubCore.Core G h)
    (hF : FarTree G h x f) (h2 : horiz G x 3 = 2) {t a b : ℕ} (ht : t = 1 ∨ t = 2)
    {r₁ r₂ : V} (dr₁ : G.dist x r₁ = 4) (dr₂ : G.dist x r₂ = 4) (hr : r₁ ≠ r₂)
    (hr1_18 : G.Adj r₁ (f 18)) (hr1_20 : G.Adj r₁ (f 20))
    (hr2_spec : (t = 1 → G.Adj r₂ (f 18) ∧ G.Adj r₂ (f 21)) ∧
      (t = 2 → G.Adj r₂ (f 19) ∧ G.Adj r₂ (f 20)))
    (ha : 10 ≤ a) (hab : a < b) (hb : b < 22) (habadj : G.Adj (f a) (f b)) :
    Feasible t a b ∧ ∃ g : ℕ → V, (∀ i < 22, g i = f i) ∧
      (∀ e ∈ E t a b, e.1 < 42 ∧ e.2 < 42) ∧
      (∀ e ∈ E t a b, G.Adj (g e.1) (g e.2)) ∧
      (∀ i ∈ cl, ∀ w, G.Adj (g i) w →
        ∃ j, ((i, j) ∈ E t a b ∨ (j, i) ∈ E t a b) ∧ w = g j) ∧
      (∀ l, 10 ≤ l → l < 22 → ∀ w, G.Adj (f l) w → G.dist x w = 4 →
        ∃ j, j < slotCount a b l ∧ w = g (rimLabel t a b l j)) ∧
      (∀ i < 42, i ∉ cl → 4 ≤ G.dist (g 0) (g i)) := by
  classical
  have ha' : a < 22 := by omega
  have hb10 : 10 ≤ b := by omega
  have hfeas : Feasible t a b :=
    feasible_of_folds C hF dr₁ dr₂ hr hr1_18 hr1_20 hr2_spec ha hab hb habadj
  have da : G.dist x (f a) = 3 := (hF.tree.dists_three ha ha').1
  have db : G.dist x (f b) = 3 := (hF.tree.dists_three hb10 hb).1
  have hu : ∀ {c d : V}, G.dist x c = 3 → G.dist x d = 3 → G.Adj c d →
      (c = f a ∧ d = f b) ∨ (c = f b ∧ d = f a) :=
    fun hc hd hcd => SingleHub44.unique_horizontal da db habadj h2 hc hd hcd
  have hor : ∀ {c d : V}, G.dist x c = 3 → G.dist x d = 3 → G.Adj c d →
      c = f a ∨ c = f b := by
    intro c d hc hd hcd
    rcases hu hc hd hcd with ⟨e, -⟩ | ⟨e, -⟩
    · exact Or.inl e
    · exact Or.inr e
  have hor_rev : ∀ {c d : V}, G.dist x c = 3 → G.dist x d = 3 → G.Adj c d →
      c = f b ∨ c = f a := by
    intro c d hc hd hcd
    rcases hor hc hd hcd with e | e
    · exact Or.inr e
    · exact Or.inl e
  have flat_a : ∀ w, G.Adj (f a) w → G.dist x w = 3 → w = f b := IsTree.one_of_hor hor da
  have flat_b : ∀ w, G.Adj (f b) w → G.dist x w = 3 → w = f a := IsTree.one_of_hor hor_rev db
  have hor_nbr : ∀ {l : ℕ}, l = a ∨ l = b → ∃ u, G.Adj (f l) u ∧ G.dist x u = 3 ∧
      (∀ w, G.Adj (f l) w → G.dist x w = 3 → w = u) ∧
      ((l = a ∧ u = f b) ∨ (l = b ∧ u = f a)) := by
    intro l hl
    by_cases hla : l = a
    · subst l; exact ⟨f b, habadj, db, flat_a, Or.inl ⟨rfl, rfl⟩⟩
    · have hlb : l = b := hl.resolve_left hla
      subst l; exact ⟨f a, habadj.symm, da, flat_b, Or.inr ⟨rfl, rfl⟩⟩
  have rim_exists (l : ℕ) : ∃ q : ℕ → V,
      (10 ≤ l → l < 22 → ∀ j < slotCount a b l, G.Adj (f l) (q j) ∧ G.dist x (q j) = 4) ∧
      (10 ≤ l → l < 22 → ∀ w, G.Adj (f l) w →
        w = f (par l) ∨ (l = a ∧ w = f b) ∨ (l = b ∧ w = f a) ∨
          ∃ j < slotCount a b l, w = q j) ∧
      ((l = 18 ∨ l = 20) → q 0 = r₁) ∧
      ((t = 1 ∧ l = 18) → q 1 = r₂) ∧
      ((t = 1 ∧ l = 21) → q 0 = r₂) ∧
      ((t = 2 ∧ l = 19) → q 0 = r₂) ∧
      ((t = 2 ∧ l = 20) → q 1 = r₂) := by
    by_cases hl : 10 ≤ l ∧ l < 22
    · rcases hl with ⟨hl, hl'⟩
      by_cases h18 : l = 18
      · subst h18
        rcases ht with rfl | rfl
        · obtain ⟨h18a, h18b⟩ := hfeas.1 rfl
          obtain ⟨q, hadj, hcl, hq0, hq1⟩ := rim_of_two_folds C hF (by decide) (by decide)
            h18a.symm h18b.symm dr₁ dr₂ hr hr1_18.symm (hr2_spec.1 rfl).1.symm
          exact ⟨q, fun _ _ => hadj, fun _ _ => hcl, fun _ => hq0, fun _ => hq1,
            by intro h; omega, by intro h; omega, by intro h; omega⟩
        · obtain ⟨q, hadj, hcl, hq0⟩ := rim_of_one_fold C hF ha' hb (by decide) (by decide)
            hor hor_nbr dr₁ hr1_18.symm
          exact ⟨q, fun _ _ => hadj, fun _ _ => hcl, fun _ => hq0, by intro h; omega,
            by intro h; omega, by intro h; omega, by intro h; omega⟩
      by_cases h20 : l = 20
      · subst h20
        rcases ht with rfl | rfl
        · obtain ⟨q, hadj, hcl, hq0⟩ := rim_of_one_fold C hF ha' hb (by decide) (by decide)
            hor hor_nbr dr₁ hr1_20.symm
          exact ⟨q, fun _ _ => hadj, fun _ _ => hcl, fun _ => hq0, by intro h; omega,
            by intro h; omega, by intro h; omega, by intro h; omega⟩
        · obtain ⟨h20a, h20b⟩ := hfeas.2 rfl
          obtain ⟨q, hadj, hcl, hq0, hq1⟩ := rim_of_two_folds C hF (by decide) (by decide)
            h20a.symm h20b.symm dr₁ dr₂ hr hr1_20.symm (hr2_spec.2 rfl).2.symm
          exact ⟨q, fun _ _ => hadj, fun _ _ => hcl, fun _ => hq0, by intro h; omega,
            by intro h; omega, by intro h; omega, fun _ => hq1⟩
      by_cases h21 : t = 1 ∧ l = 21
      · rcases h21 with ⟨rfl, rfl⟩
        obtain ⟨q, hadj, hcl, hq0⟩ := rim_of_one_fold C hF ha' hb (by decide) (by decide)
          hor hor_nbr dr₂ (hr2_spec.1 rfl).2.symm
        exact ⟨q, fun _ _ => hadj, fun _ _ => hcl, by intro h; omega, by intro h; omega,
          fun _ => hq0, by intro h; omega, by intro h; omega⟩
      by_cases h19 : t = 2 ∧ l = 19
      · rcases h19 with ⟨rfl, rfl⟩
        obtain ⟨q, hadj, hcl, hq0⟩ := rim_of_one_fold C hF ha' hb (by decide) (by decide)
          hor hor_nbr dr₂ (hr2_spec.2 rfl).1.symm
        exact ⟨q, fun _ _ => hadj, fun _ _ => hcl, by intro h; omega, by intro h; omega,
          by intro h; omega, fun _ => hq0, by intro h; omega⟩
      · obtain ⟨q, hadj, hcl⟩ := rim_of_no_fold C hF ha' hb hl hl' hor hor_nbr
        exact ⟨q, fun _ _ => hadj, fun _ _ => hcl,
          fun h => by rcases h with rfl | rfl <;> contradiction,
          fun h => absurd h.2 h18, fun h => absurd h h21,
          fun h => absurd h h19, fun h => absurd h.2 h20⟩
    · refine ⟨fun _ => r₁, fun h1 h2 => (hl ⟨h1, h2⟩).elim, fun h1 h2 => (hl ⟨h1, h2⟩).elim,
        fun h => by rcases h with rfl | rfl <;> exact (hl ⟨by decide, by decide⟩).elim,
        fun h => by rcases h with ⟨-, rfl⟩; exact (hl ⟨by decide, by decide⟩).elim,
        fun h => by rcases h with ⟨-, rfl⟩; exact (hl ⟨by decide, by decide⟩).elim,
        fun h => by rcases h with ⟨-, rfl⟩; exact (hl ⟨by decide, by decide⟩).elim,
        fun h => by rcases h with ⟨-, rfl⟩; exact (hl ⟨by decide, by decide⟩).elim⟩
  choose R hRadj hRcl hR0 hR18_1 hR21_0 hR19_0 hR20_1 using rim_exists
  have hR_source (l j : ℕ) :
      R (rimSource (aliases t) (l, j)).1 (rimSource (aliases t) (l, j)).2 = R l j := by
    by_cases h : IsAlias t l j
    · rcases (isAlias_iff ht).mp h with h20 | ⟨rfl, h21⟩ | ⟨rfl, h201⟩
      · rw [rimSource_fst h20]
        rcases Prod.mk.inj h20 with ⟨rfl, rfl⟩
        change R 18 0 = R 20 0
        rw [hR0 18 (Or.inl rfl), hR0 20 (Or.inr rfl)]
      · rw [rimSource_snd₁ h21]
        rcases Prod.mk.inj h21 with ⟨rfl, rfl⟩
        change R 18 1 = R 21 0
        rw [hR18_1 18 ⟨rfl, rfl⟩, hR21_0 21 ⟨rfl, rfl⟩]
      · rw [rimSource_snd₂ h201]
        rcases Prod.mk.inj h201 with ⟨rfl, rfl⟩
        change R 19 0 = R 20 1
        rw [hR19_0 19 ⟨rfl, rfl⟩, hR20_1 20 ⟨rfl, rfl⟩]
    · rw [rimSource_of_not_alias ht h]
  let g : ℕ → V := fun k =>
    if k < 22 then f k else
      let s := (freshSlots t a b).getD (k - 22) (18, 0)
      R s.1 s.2
  have hg_tree : ∀ i < 22, g i = f i := fun i hi => by simp [g, hi]
  have hg_source {s : ℕ × ℕ} (hs : s ∈ freshSlots t a b) :
      g (22 + (freshSlots t a b).idxOf s) = R s.1 s.2 := by
    simp [g, List.getD_eq_getElem?_getD, List.getElem?_idxOf hs]
  have hg_rim {l j : ℕ} (hl : 10 ≤ l) (hl' : l < 22) (hj : j < slotCount a b l) :
      g (rimLabel t a b l j) = R l j := by
    have hs := rimSource_mem ht hfeas hl hl' hj
    unfold rimLabel
    rw [hg_source hs, hR_source l j]
  have hErange : ∀ e ∈ E t a b, e.1 < 42 ∧ e.2 < 42 := by
    intro e he
    change e ∈ tree ++ X t a b at he
    rcases List.mem_append.mp he with htr | hx
    · obtain ⟨-, h22, hp⟩ := tree_spec e htr
      have hp22 := par_lt e.2 h22
      rw [← hp]
      exact ⟨by omega, by omega⟩
    · simp only [X, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨by omega, by omega⟩
      · obtain ⟨l, hl, hx⟩ := List.mem_flatMap.mp hx
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
        have hl' := mem_parents_iff.mp hl
        have hj' := List.mem_range.mp hj
        exact ⟨by omega, rimLabel_lt ht hfeas ha hab hb hl'.1 hl'.2 hj'⟩
  have hE : ∀ e ∈ E t a b, G.Adj (g e.1) (g e.2) := by
    intro e he
    change e ∈ tree ++ X t a b at he
    rcases List.mem_append.mp he with htr | hx
    · exact hF.tree.tree_adj hg_tree e htr
    · simp only [X, List.mem_cons] at hx
      rcases hx with rfl | hx
      · rw [hg_tree a ha', hg_tree b hb]
        exact habadj
      · obtain ⟨l, hl, hx⟩ := List.mem_flatMap.mp hx
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
        have hl' := mem_parents_iff.mp hl
        have hj' := List.mem_range.mp hj
        rw [hg_tree l hl'.2, hg_rim hl'.1 hl'.2 hj']
        exact (hRadj l hl'.1 hl'.2 j hj').1
  have hCl : ∀ i ∈ cl, ∀ w, G.Adj (g i) w →
      ∃ j, ((i, j) ∈ E t a b ∨ (j, i) ∈ E t a b) ∧ w = g j := by
    have htreeE : ∀ j < 22, 0 < j → (par j, j) ∈ E t a b := fun j hj h0 =>
      List.mem_append_left _ (mem_tree j hj h0)
    have closed0 := hF.tree.closed (E := E t a b) hg_tree htreeE
    intro i hi w hw
    simp only [cl, List.mem_range] at hi
    by_cases hi10 : i < 10
    · exact closed0 i hi10 w hw
    have il : 10 ≤ i := by omega
    rw [hg_tree i hi] at hw
    rcases hRcl i il hi w hw with hp | ha'' | hb'' | ⟨j, hj, rfl⟩
    · refine ⟨par i, Or.inr (htreeE i hi (by omega)), ?_⟩
      exact hp.trans (hg_tree _ (par_lt i hi)).symm
    · rcases ha'' with ⟨rfl, hw⟩
      refine ⟨b, Or.inl (List.mem_append_right _ (by simp [X])), ?_⟩
      exact hw.trans (hg_tree b hb).symm
    · rcases hb'' with ⟨rfl, hw⟩
      refine ⟨a, Or.inr (List.mem_append_right _ (by simp [X])), ?_⟩
      exact hw.trans (hg_tree a ha').symm
    · exact ⟨rimLabel t a b i j, Or.inl (List.mem_append_right _ (mem_X il hi hj)),
        (hg_rim il hi hj).symm⟩
  have hdist_get (k : ℕ) :
      G.dist x (let s := (freshSlots t a b).getD k (18, 0); R s.1 s.2) = 4 := by
    let s := (freshSlots t a b).getD k (18, 0)
    have hs : s ∈ freshSlots t a b ∨ s = (18, 0) := by
      by_cases hk : k < (freshSlots t a b).length
      · have he := List.getElem?_eq_getElem hk
        have hsd : s = (freshSlots t a b)[k] := by
          simp [s, List.getD_eq_getElem?_getD, he]
        exact Or.inl (hsd ▸ List.getElem_mem hk)
      · have he := List.getElem?_eq_none (by omega : (freshSlots t a b).length ≤ k)
        exact Or.inr (by simp [s, List.getD_eq_getElem?_getD, he])
    change G.dist x (R s.1 s.2) = 4
    rcases hs with hs | hs
    · obtain ⟨h1, h2', h3, -⟩ := mem_freshSlots_iff.mp hs
      exact (hRadj s.1 h1 h2' s.2 h3).2
    · rw [hs]
      exact (hRadj 18 (by decide) (by decide) 0
        (by unfold slotCount; split_ifs <;> decide)).2
  have hfar : ∀ i < 42, i ∉ cl → 4 ≤ G.dist (g 0) (g i) := by
    intro i hi hni
    simp only [cl, List.mem_range, not_lt] at hni
    have hi22 : ¬i < 22 := by omega
    have hg0 : g 0 = x := by rw [hg_tree 0 (by decide), hF.tree.root]
    rw [hg0]
    simp only [g, hi22, ↓reduceIte]
    rw [hdist_get (i - 22)]
  have hRim : ∀ l, 10 ≤ l → l < 22 → ∀ w, G.Adj (f l) w → G.dist x w = 4 →
      ∃ j, j < slotCount a b l ∧ w = g (rimLabel t a b l j) := by
    intro l hl hl' w hw dw
    rcases hRcl l hl hl' w hw with hp | ha'' | hb'' | ⟨j, hj, rfl⟩
    · have dp := (hF.tree.dists_three hl hl').2.1
      rw [hp, dp] at dw
      omega
    · rcases ha'' with ⟨rfl, rfl⟩
      rw [db] at dw
      omega
    · rcases hb'' with ⟨rfl, rfl⟩
      rw [da] at dw
      omega
    · exact ⟨j, hj, (hg_rim hl hl' hj).symm⟩
  exact ⟨hfeas, g, hg_tree, hErange, hE, hCl, hRim, hfar⟩

end MathProofs.ErdosGyarfas.DiameterFour.SingleHub42F
