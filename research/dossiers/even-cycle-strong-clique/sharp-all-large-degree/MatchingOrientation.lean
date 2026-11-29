import HeavyMatchingCover

namespace StrongCliqueWeighted

variable {W : Type*} [DecidableEq W]

/-- One named root and partner for every edge of a finite matching. -/
structure MatchingOrientation (M : Finset (Sym2 W)) where
  root : {e // e ∈ M} → W
  partner : {e // e ∈ M} → W
  edge_eq : ∀ i, i.val = s(root i, partner i)

theorem MatchingOrientation.root_mem {M : Finset (Sym2 W)}
    (O : MatchingOrientation M) (i : {e // e ∈ M}) : O.root i ∈ i.val := by
  rw [O.edge_eq]
  simp

theorem MatchingOrientation.partner_mem {M : Finset (Sym2 W)}
    (O : MatchingOrientation M) (i : {e // e ∈ M}) : O.partner i ∈ i.val := by
  rw [O.edge_eq]
  simp

theorem MatchingOrientation.root_ne_partner {H : SimpleGraph W} {M : Finset (Sym2 W)}
    (O : MatchingOrientation M) (hM : EdgeMatching H M) (i : {e // e ∈ M}) :
    O.root i ≠ O.partner i := by
  have hi := hM.1 i.val i.property
  rw [O.edge_eq i] at hi
  exact (show H.Adj (O.root i) (O.partner i) from hi).ne

theorem MatchingOrientation.disjoint_indices {H : SimpleGraph W} {M : Finset (Sym2 W)}
    (O : MatchingOrientation M) (hM : EdgeMatching H M) {i j : {e // e ∈ M}}
    (hij : i ≠ j) {u v : W} (hu : u ∈ i.val) (hv : v ∈ j.val) : u ≠ v := by
  intro he
  exact hM.2 i.val i.property j.val j.property (fun h ↦ hij (Subtype.ext h))
    u hu (he.symm ▸ hv)

theorem MatchingOrientation.root_injective {H : SimpleGraph W} {M : Finset (Sym2 W)}
    (O : MatchingOrientation M) (hM : EdgeMatching H M) : Function.Injective O.root := by
  intro i j h
  by_contra hne
  exact O.disjoint_indices hM hne (O.root_mem i) (O.root_mem j) h

theorem MatchingOrientation.partner_injective {H : SimpleGraph W} {M : Finset (Sym2 W)}
    (O : MatchingOrientation M) (hM : EdgeMatching H M) : Function.Injective O.partner := by
  intro i j h
  by_contra hne
  exact O.disjoint_indices hM hne (O.partner_mem i) (O.partner_mem j) h

theorem MatchingOrientation.root_ne_any_partner {H : SimpleGraph W} {M : Finset (Sym2 W)}
    (O : MatchingOrientation M) (hM : EdgeMatching H M) (i j : {e // e ∈ M}) :
    O.root i ≠ O.partner j := by
  by_cases h : i = j
  · subst j
    exact O.root_ne_partner hM i
  · exact O.disjoint_indices hM h (O.root_mem i) (O.partner_mem j)

/-- Any vertex predicate can be prioritized when the endpoints are named. -/
theorem MatchingOrientation.exists_prioritized (M : Finset (Sym2 W)) (P : W → Prop) :
    ∃ O : MatchingOrientation M, ∀ i, P (O.partner i) → P (O.root i) := by
  classical
  have h : ∀ i : {e // e ∈ M}, ∃ a b, i.val = s(a,b) ∧ (P b → P a) := by
    intro i
    have he : ∀ e : Sym2 W, ∃ a b, e = s(a,b) ∧ (P b → P a) := by
      intro e
      induction e using Sym2.ind with
      | h a b =>
        by_cases ha : P a
        · exact ⟨a,b,rfl,fun _ ↦ ha⟩
        · by_cases hb : P b
          · exact ⟨b,a,Sym2.eq_swap,fun _ ↦ hb⟩
          · exact ⟨a,b,rfl,fun h ↦ (hb h).elim⟩
    exact he i.val
  choose root partner hh using h
  exact ⟨⟨root,partner,fun i ↦ (hh i).1⟩,fun i ↦ (hh i).2⟩

noncomputable def matchedVertices (M : Finset (Sym2 W)) (O : MatchingOrientation M) : Finset W :=
  (Finset.univ.image O.root) ∪ (Finset.univ.image O.partner)

theorem mem_matchedVertices_iff (M : Finset (Sym2 W)) (O : MatchingOrientation M) (x : W) :
    x ∈ matchedVertices M O ↔ ∃ e ∈ M, x ∈ e := by
  constructor
  · intro hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact ⟨i.val,i.property,O.root_mem i⟩
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact ⟨i.val,i.property,O.partner_mem i⟩
  · rintro ⟨e,he,hx⟩
    let i : {e // e ∈ M} := ⟨e,he⟩
    have hh : x ∈ i.val := hx
    rw [O.edge_eq] at hh
    rcases Sym2.mem_iff.mp hh with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)

theorem matchedVertices_card {H : SimpleGraph W} {M : Finset (Sym2 W)}
    (O : MatchingOrientation M) (hM : EdgeMatching H M) :
    (matchedVertices M O).card = 2*M.card := by
  have hDis : Disjoint (Finset.univ.image O.root) (Finset.univ.image O.partner) := by
    rw [Finset.disjoint_left]
    intro z h₁ h₂
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h₁
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h₂
    exact O.root_ne_any_partner hM i j (hi.trans hj.symm)
  unfold matchedVertices
  rw [Finset.card_union_of_disjoint hDis,
    Finset.card_image_of_injective _ (O.root_injective hM),
    Finset.card_image_of_injective _ (O.partner_injective hM)]
  simp
  omega

theorem free_if_not_matched {M : Finset (Sym2 W)} (O : MatchingOrientation M) {x : W}
    (hx : x ∉ matchedVertices M O) : FreeOf M x :=
  fun e he hxE ↦ hx ((mem_matchedVertices_iff M O x).mpr ⟨e,he,hxE⟩)

theorem zero_exterior_of_heavy_mate (H : SimpleGraph W) [DecidableRel H.Adj]
    (M : Finset (Sym2 W)) (hM : MaxEdgeMatching H M) (Z : Finset W)
    (hZ : ∀ z ∈ Z, FreeOf M z) {a b : W} (hab : s(a,b) ∈ M)
    (ha : 2 ≤ (Z.filter (H.Adj a)).card) :
    Z.filter (H.Adj b) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨hy,hby⟩ := Finset.mem_filter.mp hy
  apply partner_no_free_neighbor H M hM hab (hZ y hy) (Z.filter (H.Adj a)) ha _ hby
  intro x hx
  obtain ⟨hx,hax⟩ := Finset.mem_filter.mp hx
  exact ⟨hZ x hx,hax⟩

/-- A nonheavy pair contributes at most cap exterior selected edges
combined, rather than up to twice cap. -/
theorem light_pair_exterior_bound (H : SimpleGraph W) [DecidableRel H.Adj]
    (M : Finset (Sym2 W)) (hM : MaxEdgeMatching H M) (Z : Finset W)
    (hZ : ∀ z ∈ Z, FreeOf M z) {a b : W} (hab : s(a,b) ∈ M)
    (cap : ℕ) (hcap : 2 ≤ cap)
    (ha : (Z.filter (H.Adj a)).card ≤ cap)
    (hb : (Z.filter (H.Adj b)).card ≤ cap) :
    (Z.filter (H.Adj a)).card + (Z.filter (H.Adj b)).card ≤ cap := by
  by_cases hA : 2 ≤ (Z.filter (H.Adj a)).card
  · simpa [zero_exterior_of_heavy_mate H M hM Z hZ hab hA] using ha
  by_cases hB : 2 ≤ (Z.filter (H.Adj b)).card
  · have hba : s(b,a) ∈ M := Sym2.eq_swap ▸ hab
    simpa [zero_exterior_of_heavy_mate H M hM Z hZ hba hB] using hb
  omega

#print axioms MatchingOrientation.exists_prioritized
#print axioms matchedVertices_card
#print axioms light_pair_exterior_bound

end StrongCliqueWeighted
