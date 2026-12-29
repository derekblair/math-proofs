import MathProofs.HasseJump.Frontier

/-! # Treewidth under projection with connected fibres

Assign each fibre the highest home of one of its members. Between
any occurrence and that home, a missing bag would separate the fibre.
-/

namespace HasseJump.Frontier
open HasseTreedepth Finset

variable {X Y : Type} [Fintype X] {G : X → X → Prop} {H : Y → Y → Prop} {k : ℕ}

theorem contract_width [DecidableEq Y] (f : X → Y)
    (onto : Function.Surjective f)
    (connected : ∀ y, ConnectedSet G (univ.filter fun x => f x = y))
    (lift : ∀ u v, H u v → ∃ a b, f a = u ∧ f b = v ∧ G a b)
    (width : TreewidthLE G k) : TreewidthLE H k := by
  classical
  obtain ⟨D⟩ := width
  obtain ⟨r,ok⟩ := complete G k D
  obtain ⟨T,e,home,_,anc⟩ := sound G r k ok
  let F (y) := univ.filter fun x => f x = y
  have fibre (x y) : x ∈ F y ↔ f x = y := by simp [F]
  have highest (y) : ∃ a ∈ F y, F y ⊆ below r a := by
    obtain ⟨x,hx⟩ := onto y
    exact top_connected G r ok (connected y) ⟨x,(fibre _ _).mpr hx⟩
  choose top inside up using highest
  let B (i) := (T.bag i).image f
  have root (y) : f (top y) = y := (fibre _ _).mp (inside y)
  refine ⟨⟨T.Node,T.finite,T.height,T.forest,B,
    fun i => card_image_le.trans (T.small i),fun y => T.home (top y),
    fun y => mem_image.mpr ⟨_,T.occurs _,root y⟩,?_,?_,?_⟩⟩
  · intro i y hy
    obtain ⟨x,hx,xy⟩ := mem_image.mp hy
    apply (T.above i x hx).trans
    rw [home,home]
    exact (anc _ _).mpr (mem_filter.mp (up y ((fibre _ _).mpr xy))).2
  · intro i j y hy ij jy
    by_contra miss
    have down (p : T.Node) (x : X) (hx : x ∈ T.bag p) (xy : x ∈ F y)
        (pj : Anc T.forest.parent p j) : Anc T.forest.parent (T.home x) j :=
      (common_path (T.above p x hx) pj).resolve_right fun jx =>
        miss (mem_image.mpr ⟨x,T.connected p j x hx pj jx,(fibre _ _).mp xy⟩)
    obtain ⟨x,hx,xy⟩ := mem_image.mp hy
    have start := (fibre _ _).mpr xy
    have all : ∀ v ∈ F y, Anc T.forest.parent (T.home v) j := by
      apply connected y (fun v => Anc T.forest.parent (T.home v) j)
        ⟨x,start,down i x hx start ij⟩
      intro a _ b mb aj edge
      have meet : ∃ p, a ∈ T.bag p ∧ b ∈ T.bag p := by
        rcases edge with ab | ba
        · exact T.edge _ _ ab
        obtain ⟨p,q,t⟩ := T.edge _ _ ba
        exact ⟨p,t,q⟩
      obtain ⟨p,pa,pb⟩ := meet
      exact down p b pb mb ((T.above p a pa).trans aj)
    exact miss (mem_image.mpr ⟨top y,T.connected _ j _ (T.occurs _) (all _ (inside y)) jy,root y⟩)
  · intro u v edge
    obtain ⟨a,b,ha,hb,ab⟩ := lift u v edge
    obtain ⟨i,ma,mb⟩ := T.edge a b ab
    exact ⟨i,mem_image.mpr ⟨_,ma,ha⟩,mem_image.mpr ⟨_,mb,hb⟩⟩

theorem contract_stars (f : X → Y) (c : Y → X) (root : ∀ y, f (c y) = y)
    (spoke : ∀ x, x = c (f x) ∨ G x (c (f x)) ∨ G (c (f x)) x)
    (lift : ∀ u v, H u v → ∃ a b, f a = u ∧ f b = v ∧ G a b)
    (width : TreewidthLE G k) : TreewidthLE H k := by
  classical
  refine contract_width f (fun y => ⟨_,root y⟩) ?_ lift width
  intro y P start step
  have mc : c y ∈ univ.filter (fun x => f x = y) := mem_filter.mpr ⟨mem_univ _,root y⟩
  obtain ⟨a,ma,pa⟩ := start
  have pc : P (c y) := by
    have h := spoke a
    rw [(mem_filter.mp ma).2] at h
    exact h.elim (fun e => e ▸ pa) (step a ma _ mc pa)
  intro b mb
  have h := spoke b
  rw [(mem_filter.mp mb).2] at h
  exact h.elim (fun e => e.symm ▸ pc) (fun u => step _ mc b mb pc u.symm)

end HasseJump.Frontier
