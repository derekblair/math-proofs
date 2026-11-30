import FlexibleEdgeBudget

namespace StrongCliqueWeighted
variable {W : Type*} [DecidableEq W]

/-- At most one light endpoint can contribute mate contacts if the other has an exterior edge. -/
theorem nonrich_pair_cost
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (M : Finset (Sym2 W)) (hM : MaxEdgeMatching H M) (O : MatchingOrientation M)
    (Z : Finset W) (hZ : ∀ z ∈ Z, FreeOf M z)
    (A : Finset {e // e ∈ M})
    (hheavy : ∀ i ∈ A, 2 ≤ (Z.filter (H.Adj (O.root i))).card)
    (cap : ℕ) (hcap : 2 ≤ cap) (i : {e // e ∈ M}) (hi : i ∉ A)
    (ha : (Z.filter (H.Adj (O.root i))).card ≤ cap)
    (hb : (Z.filter (H.Adj (O.partner i))).card ≤ cap)
    (hm : ∀ v, v = O.root i ∨ v = O.partner i →
      ((A.image O.partner).filter (H.Adj v)).card ≤ A.card/2) :
    let J := A.image O.partner
    let a := O.root i
    let b := O.partner i
    (Z.filter (H.Adj a)).card + (Z.filter (H.Adj b)).card +
      (J.filter (H.Adj a)).card + (J.filter (H.Adj b)).card ≤
      (A.card/2)+(max cap (A.card/2)) := by
  classical
  let J := A.image O.partner
  let a := O.root i
  let b := O.partner i
  change (Z.filter (H.Adj a)).card + (Z.filter (H.Adj b)).card +
    (J.filter (H.Adj a)).card + (J.filter (H.Adj b)).card ≤ _
  have hab : s(a,b) ∈ M := O.edge_eq i ▸ i.property
  have hba : s(b,a) ∈ M := Sym2.eq_swap ▸ hab
  have hk := light_pair_exterior_bound H M hM Z hZ hab cap hcap ha hb
  have hj : ∀ v, v = a ∨ v = b → (J.filter (H.Adj v)).card ≤ A.card/2 :=
    fun v hv ↦ hm v hv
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
    have hJ := hj a (Or.inl rfl)
    have := Nat.le_max_left cap (A.card/2)
    omega
  by_cases hbZ : (Z.filter (H.Adj b)).Nonempty
  · obtain ⟨x,hx⟩ := hbZ
    obtain ⟨hxZ,hbx⟩ := Finset.mem_filter.mp hx
    have hz := hcross hba (Sym2.eq_swap.trans (O.edge_eq i).symm) hxZ hbx
    have hJ := hj b (Or.inr rfl)
    have := Nat.le_max_left cap (A.card/2)
    omega
  have ha0 : (Z.filter (H.Adj a)).card = 0 := by
    by_contra h
    exact haZ (Finset.card_pos.mp (by omega))
  have hb0 : (Z.filter (H.Adj b)).card = 0 := by
    by_contra h
    exact hbZ (Finset.card_pos.mp (by omega))
  have hJa := hj a (Or.inl rfl)
  have hJb := hj b (Or.inr rfl)
  have := Nat.le_max_right cap (A.card/2)
  omega

#print axioms nonrich_pair_cost
end StrongCliqueWeighted
