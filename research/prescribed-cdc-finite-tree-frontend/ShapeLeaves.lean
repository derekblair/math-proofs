import TreeBranching

namespace MarkedTreeCut.TreeOrientation

open SimpleGraph
universe u
variable {V : Type u} {G : SimpleGraph V} [Fintype V]

inductive Below (ht : G.IsTree) (r : V) : V → V → Prop
  | refl (x : V) : Below ht r x x
  | snoc {x y z : V} (h : Below ht r x y) (e : z ∈ children ht r y) :
      Below ht r x z

variable {ht : G.IsTree} {r : V}

theorem Below.depth_le {x y : V} (p : Below ht r x y) : depth ht r x ≤ depth ht r y := by
  induction p with
  | refl => exact le_rfl
  | snoc _ e ih =>
      have h := (mem_children _ _ _ _).mp e
      omega

theorem Below.cons {x y z : V} (e : y ∈ children ht r x) (p : Below ht r y z) :
    Below ht r x z := by
  induction p with
  | refl => exact .snoc (.refl _) e
  | snoc _ e' ih => exact .snoc ih e'

theorem Below.first_step {x z : V} (p : Below ht r x z) (hn : x ≠ z) :
    ∃ y, y ∈ children ht r x ∧ Below ht r y z := by
  induction p with
  | refl => exact (hn rfl).elim
  | @snoc y z p e ih =>
    by_cases he : x = y
    · subst y
      exact ⟨z,e,.refl _⟩
    · obtain ⟨w,hw,hp⟩ := ih he
      exact ⟨w,hw,.snoc hp e⟩

theorem Below.start_eq_of_equal_depth {x y z : V}
    (p : Below ht r x z) (q : Below ht r y z)
    (hd : depth ht r x = depth ht r y) : x=y := by
  induction p generalizing y with
  | refl =>
      cases q with
      | refl => rfl
      | snoc q e =>
        have hs := (mem_children _ _ _ _).mp e
        have hq := q.depth_le
        omega
  | snoc p e ih =>
      cases q with
      | refl =>
        have hs := (mem_children _ _ _ _).mp e
        have hp := p.depth_le
        omega
      | snoc q f =>
        have hs := (mem_children _ _ _ _).mp e
        have hf := (mem_children _ _ _ _).mp f
        obtain rfl := predecessor_unique ht r hs.1 hf.1 hs.2 hf.2
        exact ih q hd

theorem below_root (ht : G.IsTree) (r v : V) : Below ht r r v := by
  refine (measure (depth ht r)).wf.induction (C := fun x => Below ht r r x) v ?_
  intro x ih
  by_cases h : r = x
  · subst x
    exact .refl _
  · obtain ⟨y,hadj,hy⟩ := predecessor_exists ht h
    have hy' : depth ht r y < depth ht r x := by omega
    exact .snoc (ih y hy') ((mem_children _ _ _ _).mpr ⟨hadj,hy⟩)

def leafList : Branch V → List V
  | .leaf x => [x]
  | .fork p q => leafList p ++ leafList q

theorem Shape.leaf_iff {x z : V} {t : Branch V} (h : Shape ht r x t) :
    z ∈ leafList t ↔ Below ht r x z ∧ (children ht r z).card=0 := by
  induction h with
  | leaf x hx =>
      constructor
      · intro h
        have hz : z=x := List.mem_singleton.mp h
        subst z
        exact ⟨.refl _,hx⟩
      · rintro ⟨p,_⟩
        by_contra hn
        have hn' : x≠z := fun e => hn (by simpa [leafList] using e.symm)
        obtain ⟨y,hy,_⟩ := p.first_step hn'
        rw [Finset.card_eq_zero.mp hx] at hy
        exact Finset.notMem_empty y hy
  | @fork x y w p q hn hc hp hq ihp ihq =>
      simp only [leafList, List.mem_append, ihp, ihq]
      constructor
      · rintro (⟨a,d⟩|⟨a,d⟩)
        · exact ⟨a.cons ((hc y).mpr (Or.inl rfl)),d⟩
        · exact ⟨a.cons ((hc w).mpr (Or.inr rfl)),d⟩
      · rintro ⟨a,d⟩
        have hn' : x ≠ z := by
          intro e
          subst z
          have fy := (hc y).mpr (Or.inl rfl)
          rw [Finset.card_eq_zero.mp d] at fy
          exact Finset.notMem_empty y fy
        obtain ⟨j,hj,k⟩ := a.first_step hn'
        rcases (hc j).mp hj with rfl|rfl
        · exact Or.inl ⟨k,d⟩
        · exact Or.inr ⟨k,d⟩

theorem Shape.leaf_nodup {x : V} {t : Branch V} (h : Shape ht r x t) :
    (leafList t).Nodup := by
  induction h with
  | leaf _ _ => simp [leafList]
  | @fork v x y p q hne hc hp hq ihp ihq =>
      rw [leafList,List.nodup_append]
      refine ⟨ihp,ihq,?_⟩
      intro z hz w hw he
      subst w
      have bp := (hp.leaf_iff.mp hz).1
      have bq := (hq.leaf_iff.mp hw).1
      have dx := ((mem_children _ _ _ _).mp ((hc x).mpr (Or.inl rfl))).2
      have dy := ((mem_children _ _ _ _).mp ((hc y).mpr (Or.inr rfl))).2
      exact hne (bp.start_eq_of_equal_depth bq (dx.trans dy.symm))


variable [∀ v, Fintype (G.neighborSet v)]

/-- The binary tree obtained from the unique stem of a degree-one root
has each other physical leaf exactly once. -/
theorem leaf_stem_complete (ht : G.IsTree) (r : V)
    (hdeg : ∀ v : V, G.degree v = 1 ∨ G.degree v = 3)
    (hr : G.degree r = 1) :
    ∃ (x : V) (t : Branch V), G.Adj r x ∧ Shape ht r x t ∧
      (leafList t).Nodup ∧
      ∀ z, z ∈ leafList t ↔ z ≠ r ∧ G.degree z = 1 := by
  classical
  obtain ⟨x,hx,honly,t,ht'⟩ := leaf_stem_shape ht r hdeg hr
  refine ⟨x,t,hx,ht',ht'.leaf_nodup,?_⟩
  intro z
  rw [ht'.leaf_iff]
  have hxc : x ∈ children ht r r := by
    rw [children_root, mem_neighborFinset]
    exact hx
  have hdx := ((mem_children ht r r x).mp hxc).2
  constructor
  · rintro ⟨hz,hc⟩
    have hne : r ≠ z := by
      intro e
      subst z
      have hzz := hz.depth_le
      omega
    have hs := children_card_succ ht hne
    exact ⟨hne.symm,by omega⟩
  · rintro ⟨hn,hdeg⟩
    obtain ⟨y,hy,hb⟩ := (below_root ht r z).first_step hn.symm
    have hy' := ((mem_children ht r r y).mp hy).1
    obtain rfl := (honly y).mp hy'
    have hs := children_card_succ ht hn.symm
    exact ⟨hb,by omega⟩

#print axioms below_root
#print axioms Shape.leaf_iff
#print axioms Shape.leaf_nodup
#print axioms leaf_stem_complete
end MarkedTreeCut.TreeOrientation
