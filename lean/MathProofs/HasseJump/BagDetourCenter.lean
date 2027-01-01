import MathProofs.HasseJump.Frontier

/-! # A common bag for connected regions

Consider the union of all occurrence subtrees of the vertices in a
region. One of the shallowest vertex homes is the top of this union.
The deepest of these tops meets every region when the regions meet in
pairs. We allow a forest of bags, and do not assume symmetry of G.
-/

namespace HasseJump.Frontier.Detour
open Finset HasseTreedepth

variable {V I : Type} {G : V → V → Prop} {k : ℕ}
  (T : Decomposition G k) {C : Finset V}

private theorem toward_top {i j l : T.Node} (a : Anc T.forest.parent i j)
    (b : Anc T.forest.parent i l) (d : T.forest.depth l ≤ T.forest.depth j) :
    Anc T.forest.parent j l := by
  rcases common_path a b with h | h
  · exact h
  rcases ancestor_depth T.forest h with e | lt
  · rw [e]
    exact .refl
  exact (d.not_gt lt).elim

/-- Every home in a connected region descends from its shallowest home. -/
theorem region_top (con : ConnectedSet G C) {t : V} (mt : t ∈ C)
    (low : ∀ v ∈ C, T.forest.depth (T.home t) ≤ T.forest.depth (T.home v)) :
    ∀ v ∈ C, Anc T.forest.parent (T.home v) (T.home t) := by
  refine con (fun v => Anc T.forest.parent (T.home v) (T.home t)) ⟨t,mt,.refl⟩ ?_
  intro u _ v mv ut edge
  rcases edge with e | e
  · obtain ⟨i,a,b⟩ := T.edge u v e
    exact toward_top T (T.above _ _ b) ((T.above _ _ a).trans ut) (low v mv)
  obtain ⟨i,b,a⟩ := T.edge v u e
  exact toward_top T (T.above _ _ b) ((T.above _ _ a).trans ut) (low v mv)

/-- A bag separating a home in the region from a home no deeper
than that bag must meet the region. -/
theorem region_cut (con : ConnectedSet G C) {v t : V} {j : T.Node}
    (mv : v ∈ C) (mt : t ∈ C) (up : Anc T.forest.parent (T.home v) j)
    (low : T.forest.depth (T.home t) ≤ T.forest.depth j) :
    ∃ x ∈ C, x ∈ T.bag j := by
  by_contra miss
  have tj : Anc T.forest.parent (T.home t) j := by
    refine con (fun x => Anc T.forest.parent (T.home x) j) ⟨v,mv,up⟩ ?_ t mt
    intro x _ y my xj edge
    have both : ∃ i, x ∈ T.bag i ∧ y ∈ T.bag i := by
      rcases edge with e | e
      · exact T.edge _ _ e
      obtain ⟨i,b,a⟩ := T.edge _ _ e
      exact ⟨i,a,b⟩
    obtain ⟨i,a,b⟩ := both
    have ij := (T.above i x a).trans xj
    rcases common_path (T.above i y b) ij with h | h
    · exact h
    exact (miss ⟨y,my,T.connected i j y b ij h⟩).elim
  rcases ancestor_depth T.forest tj with e | lt
  · exact miss ⟨t,mt,e ▸ T.occurs t⟩
  exact low.not_gt lt

/-- A finite family of connected regions meeting in pairs has one
bag meeting them all. The diagonal case supplies nonemptiness. -/
theorem region_bag {S : Finset I} {R : I → Finset V} (ne : S.Nonempty)
    (con : ∀ x ∈ S, ConnectedSet G (R x))
    (meet : ∀ x ∈ S, ∀ y ∈ S, ∃ v ∈ R x, v ∈ R y) :
    ∃ i, ∀ x ∈ S, ∃ v ∈ R x, v ∈ T.bag i := by
  classical
  let depth := fun v => T.forest.depth (T.home v)
  let tops := fun x => (R x).filter fun t => ∀ v ∈ R x, depth t ≤ depth v
  have has (x) (mx : x ∈ S) : (tops x).Nonempty := by
    obtain ⟨v,mv,_⟩ := meet x mx x mx
    obtain ⟨t,mt,low⟩ := exists_min_image (R x) depth ⟨v,mv⟩
    exact ⟨t,mem_filter.mpr ⟨mt,low⟩⟩
  have anyTop : (S.biUnion tops).Nonempty := by
    obtain ⟨x,mx⟩ := ne
    obtain ⟨v,mv⟩ := has x mx
    exact ⟨v,mem_biUnion.mpr ⟨x,mx,mv⟩⟩
  obtain ⟨t,mt,deep⟩ := exists_max_image (S.biUnion tops) depth anyTop
  obtain ⟨x,mx,tx⟩ := mem_biUnion.mp mt
  obtain ⟨inX,low⟩ := mem_filter.mp tx
  refine ⟨T.home t,fun y my => ?_⟩
  obtain ⟨v,vx,vy⟩ := meet x mx y my
  obtain ⟨u,mu⟩ := has y my
  exact region_cut T (con y my) vy (mem_filter.mp mu).1
    (region_top T (con x mx) inX low v vx) (deep u (mem_biUnion.mpr ⟨y,my,mu⟩))

end HasseJump.Frontier.Detour
