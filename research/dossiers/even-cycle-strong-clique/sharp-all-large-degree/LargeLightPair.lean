import IndependentMateBudget

namespace StrongCliqueWeighted
open scoped BigOperators
variable {W : Type*} [DecidableEq W]

theorem nonlarge_pair_cost
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (M : Finset (Sym2 W)) (hM : MaxEdgeMatching H M) (O : MatchingOrientation M)
    (Z : Finset W) (hZ : ∀ z ∈ Z, FreeOf M z)
    (A : Finset {e // e ∈ M})
    (hheavy : ∀ i ∈ A, 2 ≤ (Z.filter (H.Adj (O.root i))).card)
    (i : {e // e ∈ M}) (hi : i ∉ A)
    (ha : (Z.filter (H.Adj (O.root i))).card < 2)
    (hb : (Z.filter (H.Adj (O.partner i))).card < 2) :
    let J := A.image O.partner
    let a := O.root i
    let b := O.partner i
    (Z.filter (H.Adj a)).card + (Z.filter (H.Adj b)).card +
      (J.filter (H.Adj a)).card + (J.filter (H.Adj b)).card ≤
      A.card + max 2 A.card := by
  classical
  let J := A.image O.partner
  let a := O.root i
  let b := O.partner i
  change (Z.filter (H.Adj a)).card + (Z.filter (H.Adj b)).card +
    (J.filter (H.Adj a)).card + (J.filter (H.Adj b)).card ≤ _
  have hab : s(a,b) ∈ M := O.edge_eq i ▸ i.property
  have hba : s(b,a) ∈ M := Sym2.eq_swap ▸ hab
  have hJC : J.card = A.card := Finset.card_image_of_injective _ (O.partner_injective hM.1)
  have hj : ∀ v, (J.filter (H.Adj v)).card ≤ A.card := by
    intro v
    rw [← hJC]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  change (Z.filter (H.Adj a)).card < 2 at ha
  change (Z.filter (H.Adj b)).card < 2 at hb
  have hcross : ∀ {u v x}, s(u,v) ∈ M → s(u,v) = i.val →
      x ∈ Z → H.Adj u x → (J.filter (H.Adj v)).card = 0 := by
    intro u v x huv hI hx hux
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨hyJ,hvy⟩ := Finset.mem_filter.mp hy
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hyJ
    have hne : i.val ≠ j.val := fun he ↦ hi ((Subtype.ext he : i = j).symm ▸ hj)
    exact no_partner_contact_opposite_outside H M hM Z hZ huv
      (O.edge_eq j ▸ j.property) (by rw [hI,← O.edge_eq j]; exact hne)
      hx hux (hheavy j hj) hvy
  by_cases haZ : (Z.filter (H.Adj a)).Nonempty
  · obtain ⟨x,hx⟩ := haZ
    obtain ⟨hxZ,hax⟩ := Finset.mem_filter.mp hx
    have hz := hcross hab (O.edge_eq i).symm hxZ hax
    have hJ := hj a
    have := Nat.le_max_left 2 A.card
    omega
  by_cases hbZ : (Z.filter (H.Adj b)).Nonempty
  · obtain ⟨x,hx⟩ := hbZ
    obtain ⟨hxZ,hbx⟩ := Finset.mem_filter.mp hx
    have hz := hcross hba (Sym2.eq_swap.trans (O.edge_eq i).symm) hxZ hbx
    have hJ := hj b
    have := Nat.le_max_left 2 A.card
    omega
  have ha0 : (Z.filter (H.Adj a)).card = 0 := by
    by_contra h
    exact haZ (Finset.card_pos.mp (by omega))
  have hb0 : (Z.filter (H.Adj b)).card = 0 := by
    by_contra h
    exact hbZ (Finset.card_pos.mp (by omega))
  have hJa := hj a
  have hJb := hj b
  have := Nat.le_max_right 2 A.card
  omega

/-- A large pair is oriented toward an endpoint with at least two exterior neighbors. -/
def largeLightFront (H : SimpleGraph W) [DecidableRel H.Adj]
    {M : Finset (Sym2 W)} (O : MatchingOrientation M) (Z : Finset W)
    (i : {e // e ∈ M}) : W :=
  if 2 ≤ (Z.filter (H.Adj (O.root i))).card then O.root i else O.partner i

def largeLightBack (H : SimpleGraph W) [DecidableRel H.Adj]
    {M : Finset (Sym2 W)} (O : MatchingOrientation M) (Z : Finset W)
    (i : {e // e ∈ M}) : W :=
  if 2 ≤ (Z.filter (H.Adj (O.root i))).card then O.partner i else O.root i

theorem largeLightBack_inj (H : SimpleGraph W) [DecidableRel H.Adj]
    {M : Finset (Sym2 W)} (hM : MaxEdgeMatching H M)
    (O : MatchingOrientation M) (Z : Finset W) :
    Function.Injective (largeLightBack H O Z) := by
  intro i j h
  unfold largeLightBack at h
  split at h <;> split at h
  · exact O.partner_injective hM.1 h
  · exact (O.root_ne_any_partner hM.1 j i h.symm).elim
  · exact (O.root_ne_any_partner hM.1 i j h).elim
  · exact O.root_injective hM.1 h

theorem largeLightFrontBack_eq (H : SimpleGraph W) [DecidableRel H.Adj]
    {M : Finset (Sym2 W)} (O : MatchingOrientation M) (Z : Finset W)
    (i : {e // e ∈ M}) :
    s(largeLightFront H O Z i, largeLightBack H O Z i) = i.val := by
  by_cases hf : 2 ≤ (Z.filter (H.Adj (O.root i))).card
  · simpa [largeLightFront,largeLightBack,hf] using (O.edge_eq i).symm
  · simpa [largeLightFront,largeLightBack,hf] using
      (Sym2.eq_swap.trans (O.edge_eq i).symm :
        s(O.partner i,O.root i) = i.val)

/-- The non-exterior ends of two large pairs cannot be joined by a selected edge. -/
theorem largeLightBack_independent (H : SimpleGraph W) [DecidableRel H.Adj]
    (M : Finset (Sym2 W)) (hM : MaxEdgeMatching H M)
    (O : MatchingOrientation M) (Z : Finset W) (hZ : ∀ z ∈ Z, FreeOf M z)
    (i j : {e // e ∈ M})
    (hi : 2 ≤ (Z.filter (H.Adj (O.root i))).card ∨
      2 ≤ (Z.filter (H.Adj (O.partner i))).card)
    (hj : 2 ≤ (Z.filter (H.Adj (O.root j))).card ∨
      2 ≤ (Z.filter (H.Adj (O.partner j))).card) :
    ¬ H.Adj (largeLightBack H O Z i) (largeLightBack H O Z j) := by
  intro hij
  have hn : i.val ≠ j.val := fun he ↦ hij.ne (congrArg (largeLightBack H O Z) (Subtype.ext he))
  have hfront (u : {e // e ∈ M}) (hu : 2 ≤ (Z.filter (H.Adj (O.root u))).card ∨
        2 ≤ (Z.filter (H.Adj (O.partner u))).card) :
      2 ≤ (Z.filter (H.Adj (largeLightFront H O Z u))).card := by
    by_cases h : 2 ≤ (Z.filter (H.Adj (O.root u))).card
    · simpa [largeLightFront,h] using h
    · simpa [largeLightFront,h] using hu.resolve_left h
  have he := Finset.card_pos.mp (show 0 < (Z.filter (H.Adj (largeLightFront H O Z i))).card
    from lt_of_lt_of_le (by decide : 0 < 2) (hfront i hi))
  obtain ⟨x,hx⟩ := he
  obtain ⟨hxZ,hax⟩ := Finset.mem_filter.mp hx
  have hm (u : {e // e ∈ M}) : s(largeLightFront H O Z u,largeLightBack H O Z u) ∈ M := by
    rw [largeLightFrontBack_eq H O Z u]
    exact u.property
  exact no_partner_contact_opposite_outside H M hM Z hZ (hm i) (hm j)
    (by rw [largeLightFrontBack_eq H O Z i, largeLightFrontBack_eq H O Z j]; exact hn)
    hxZ hax (hfront j hj) hij

#print axioms nonlarge_pair_cost
#print axioms largeLightBack_independent
end StrongCliqueWeighted
