import MathProofs.HasseJump.BagLeafLayoutProject

/-! # Lifting walks past a composed contraction

An edge lifts between some two preimages. Connected fibres allow
either preimage to be changed at will. In particular, a walk avoiding
the surviving image of a cut lifts to one avoiding the original cut.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Price.Nested
open Finset Select

variable {n : ℕ} {G H : Fin n → Fin n → Bool} {U S T : Area n}
  {f : Fin n → Fin n} {x y i j : Fin n}

def Almost (G : Fin n → Fin n → Bool) (S : Area n) : Prop :=
  ∃ E ⊆ S, E.card ≤ 1 ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x ∉ E → y ∉ E → G x y = true

theorem Almost.restrict (h : Almost G S) (sub : T ⊆ S) : Almost G T := by
  obtain ⟨E,_,size,cl⟩ := h
  refine ⟨T ∩ E,inter_subset_left,(card_le_card inter_subset_right).trans size,?_⟩
  exact fun x mx y my ne a b => cl x (sub mx) y (sub my) ne
    (fun p => a (mem_inter.mpr ⟨mx,p⟩)) (fun p => b (mem_inter.mpr ⟨my,p⟩))

theorem Projection.almost (p : Projection G H U f) (h : Almost G S) :
    Almost H (U ∩ S.image f) := by
  obtain ⟨E,sub,size,cl⟩ := h
  refine ⟨U ∩ E.image f,inter_subset_inter subset_rfl (image_subset_image sub),
    (card_le_card inter_subset_right).trans (card_image_le.trans size),?_⟩
  intro a ma b mb ne oa ob
  obtain ⟨ua,ia⟩ := mem_inter.mp ma
  obtain ⟨ub,ib⟩ := mem_inter.mp mb
  obtain ⟨x,mx,rfl⟩ := mem_image.mp ia
  obtain ⟨y,my,rfl⟩ := mem_image.mp ib
  exact p.edge x y ua ub ne (cl x mx y my (fun e => ne (congrArg f e))
    (fun m => oa (mem_inter.mpr ⟨ua,mem_image_of_mem _ m⟩))
    (fun m => ob (mem_inter.mpr ⟨ub,mem_image_of_mem _ m⟩)))

theorem avoid_image (m : x ∈ U \ S.image f) (fi : f i = x) : i ∈ univ \ S :=
  mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_sdiff.mp m).2 (mem_image.mpr ⟨i,h,fi⟩)⟩

theorem Projection.within (p : Projection G H U f) (sym : ∀ u v, G u v = G v u)
    (m : x ∈ U \ S.image f) (fi : f i = x) (fj : f j = x) :
    j = i ∨ Link G (univ \ S) i j := by
  let F := univ.filter (fun z => f z = x)
  have mi : i ∈ F := mem_filter.mpr ⟨mem_univ _,fi⟩
  have mj : j ∈ F := mem_filter.mpr ⟨mem_univ _,fj⟩
  have ok : connectedBit G F = true := (connectedBit_iff sym).mpr (p.model.1 x)
  rw [connectedBit,decide_eq_true_eq] at ok
  exact ((mem_liveSide mi).mp (ok i mi mj)).2.imp_right fun path =>
    path.mono (fun _ h => avoid_image m (mem_filter.mp h).2)

theorem Projection.pullEdge (p : Projection G H U f) (sym : ∀ u v, G u v = G v u)
    (mx : x ∈ U \ S.image f) (my : y ∈ U \ S.image f)
    (fi : f i = x) (fj : f j = y) (e : H x y = true) : Link G (univ \ S) i j := by
  obtain ⟨a,b,fa,fb,edge⟩ := p.model.2 x (mem_sdiff.mp mx).1 y (mem_sdiff.mp my).1 e
  have left : Link G (univ \ S) i b := by
    rcases p.within sym mx fi fa with eq | h
    · exact .edge (eq ▸ edge)
    exact h.trans (.edge edge) (avoid_image mx fa)
  rcases p.within sym my fb fj with eq | h
  · exact eq.symm ▸ left
  exact left.trans h (avoid_image my fb)

theorem Projection.pullLink (p : Projection G H U f) (sym : ∀ u v, G u v = G v u)
    (mx : x ∈ U \ S.image f) (my : y ∈ U \ S.image f)
    (fi : f i = x) (fj : f j = y) (path : Link H (U \ S.image f) x y) :
    Link G (univ \ S) i j := by
  obtain ⟨l,route,inside⟩ := path
  induction route generalizing i with
  | edge e => exact p.pullEdge sym mx my fi fj e
  | @step a b bs e _ ih =>
    obtain ⟨mb,tail⟩ := List.forall_mem_cons.mp inside
    have fb := p.fixed b (mem_sdiff.mp mb).1
    exact (p.pullEdge sym mx mb fi fb e).trans (ih mb fb tail) (avoid_image mb fb)

end HasseJump.Frontier.Detour.Leaf.Port.Price.Nested
