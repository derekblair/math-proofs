import FlowOnTree

namespace MarkedTreeCut.TreeOrientation

open SimpleGraph
open scoped BigOperators
universe u v
variable {V : Type u} {G : SimpleGraph V} [Fintype V]
variable {L : Type v}
variable {ht : G.IsTree} {r : V}

noncomputable def downSet (ht : G.IsTree) (r x : V) : Finset V := by
  classical
  exact Finset.univ.filter (Below ht r x)

theorem mem_downSet (x z : V) : z ∈ downSet ht r x ↔ Below ht r x z := by
  classical
  simp [downSet]

noncomputable def cutAt (ht : G.IsTree) (r : V) (side : V → Bool) (x : V) : Nat :=
  ∑ z ∈ children ht r x, mismatch (side x) (side z)

noncomputable def belowCut (ht : G.IsTree) (r x : V) (side : V → Bool) : Nat :=
  ∑ z ∈ downSet ht r x, cutAt ht r side z

theorem belowCut_congr {x : V} {s t : V → Bool}
    (e : ∀ w, Below ht r x w → s w=t w) : belowCut ht r x s = belowCut ht r x t := by
  unfold belowCut
  apply Finset.sum_congr rfl
  intro z hz
  have hd := (mem_downSet x z).mp hz
  unfold cutAt
  apply Finset.sum_congr rfl
  intro y hy
  rw [e z hd,e y (.snoc hd hy)]

theorem downSet_leaf {x : V} (hc : (children ht r x).card=0) :
    downSet ht r x = {x} := by
  classical
  ext z
  rw [mem_downSet,Finset.mem_singleton]
  constructor
  · intro h
    by_contra hn
    obtain ⟨w,hw,_⟩ := h.first_step (Ne.symm hn)
    simp [Finset.card_eq_zero.mp hc] at hw
  · rintro rfl
    exact .refl _

private theorem splice_cut {x y z : V} {p q : Branch V}
    (hyz : y ≠ z) (hc : ∀ i, i ∈ children ht r x ↔ i=y ∨ i=z)
    (sp : Shape ht r y p) (sq : Shape ht r z q)
    (u : Bool) (s t : V → Bool) :
    ∃ e : V → Bool, e x=u ∧
      belowCut ht r x e =
        belowCut ht r y s + mismatch u (s y) + (belowCut ht r z t + mismatch u (t z)) ∧
      (∀ j ∈ leafList p, e j=s j) ∧ (∀ j ∈ leafList q, e j=t j) := by
  classical
  have hy : y ∈ children ht r x := (hc y).mpr (Or.inl rfl)
  have hz : z ∈ children ht r x := (hc z).mpr (Or.inr rfl)
  have hdy := ((mem_children _ _ _ _).mp hy).2
  have hdz := ((mem_children _ _ _ _).mp hz).2
  have apart (j : V) (bp : Below ht r y j) (bq : Below ht r z j) : False :=
    hyz (bp.start_eq_of_equal_depth bq (hdy.trans hdz.symm))
  let e (j : V) := if Below ht r y j then s j else if Below ht r z j then t j else u
  have eqP (j : V) (h : Below ht r y j) : e j=s j := by simp [e,h]
  have eqQ (j : V) (h : Below ht r z j) : e j=t j := by
    have hn : ¬Below ht r y j := fun hp => apart j hp h
    simp [e,h,hn]
  have hyx : ¬Below ht r y x := by intro h; have h' := h.depth_le; omega
  have hzx : ¬Below ht r z x := by intro h; have h' := h.depth_le; omega
  have ex : e x=u := by simp [e,hyx,hzx]
  have hs : downSet ht r x = insert x (downSet ht r y ∪ downSet ht r z) := by
    ext j
    rw [Finset.mem_insert,Finset.mem_union,mem_downSet,mem_downSet,mem_downSet]
    constructor
    · intro h
      by_cases hj : x=j
      · exact Or.inl hj.symm
      · obtain ⟨i,hi,hi'⟩ := h.first_step hj
        rcases (hc i).mp hi with rfl|rfl
        · exact Or.inr (Or.inl hi')
        · exact Or.inr (Or.inr hi')
    · rintro (rfl|hp|hq)
      · exact .refl _
      · exact hp.cons hy
      · exact hq.cons hz
  have hxnot : x ∉ downSet ht r y ∪ downSet ht r z := by
    simp [Finset.mem_union,mem_downSet,hyx,hzx]
  have hdisj : Disjoint (downSet ht r y) (downSet ht r z) := by
    apply Finset.disjoint_left.mpr
    intro j h1 h2
    exact apart j ((mem_downSet _ _).mp h1) ((mem_downSet _ _).mp h2)
  have hk : children ht r x = {y,z} := by
    ext j
    simpa using hc j
  refine ⟨e,ex,?_,fun i h => eqP _ (sp.leaf_iff.mp h).1,
    fun i h => eqQ _ (sq.leaf_iff.mp h).1⟩
  have heq : belowCut ht r x e = cutAt ht r e x + (belowCut ht r y e + belowCut ht r z e) := by
    unfold belowCut
    rw [hs,Finset.sum_insert hxnot,Finset.sum_union hdisj]
  rw [heq,belowCut_congr eqP,belowCut_congr eqQ]
  unfold cutAt
  rw [hk,Finset.sum_pair hyz,ex,eqP y (.refl y),eqQ z (.refl z)]
  omega

/-- Any abstract cut on the branch lifts with the same count on
oriented physical edges and gives the required side to every leaf. -/
theorem Shape.liftCut (m : V → L) (marks : L → Bool) {x : V} {t : Branch V}
    (sh : Shape ht r x t) {b : Bool} {n : Nat}
    (hw : Realizes marks (relabel m t) b n) :
    ∃ e : V → Bool, e x=b ∧ belowCut ht r x e=n ∧
      ∀ j ∈ leafList t, e j=marks (m j) := by
  classical
  induction sh generalizing b n with
  | leaf x hx =>
    change Realizes marks (.leaf (m x)) b n at hw
    cases hw
    refine ⟨fun _ => marks (m x),rfl,?_,?_⟩
    · unfold belowCut cutAt
      rw [downSet_leaf hx,Finset.sum_singleton,Finset.card_eq_zero.mp hx,Finset.sum_empty]
    · intro j hj
      have h : j=x := List.mem_singleton.mp hj
      subst j
      rfl
  | @fork x y z p q hyz hc sp sq ip iq =>
    change Realizes marks (.fork (relabel m p) (relabel m q)) b n at hw
    cases hw with
    | fork hp hq =>
      obtain ⟨s,hs,cs,ls⟩ := ip hp
      obtain ⟨t,ht',ct,lt⟩ := iq hq
      obtain ⟨e,he,ce,ep,eq⟩ := splice_cut hyz hc sp sq b s t
      refine ⟨e,he,by rw [ce,cs,ct,hs,ht'],?_⟩
      intro j hj
      rcases List.mem_append.mp hj with h|h
      · exact (ep j h).trans (ls j h)
      · exact (eq j h).trans (lt j h)

#print axioms Shape.liftCut
end MarkedTreeCut.TreeOrientation
