import MathProofs.HasseJump.BagLeafMessage

/-! # Splitting an unrestricted branch into residual components

At a given root bag every component outside the bag is either wholly
present or wholly absent. Test each present component separately with
the same root, then join its tree at a copy of that root.
-/

namespace HasseJump.Frontier.Detour.Leaf.Direction
open Finset Guide

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {U B D E F : Area n}

private theorem join_hidden (sym : ∀ x y, G x y = G y x)
    (left : (B,D) ∈ hidden G U k) (right : (B,E) ∈ hidden G U k)
    (meet : D ∩ E ⊆ B) : (B,D ∪ E) ∈ hidden G U k := by
  obtain ⟨l,sl,vl,el⟩ := (mem_hidden sym).mp left
  obtain ⟨r,sr,vr,er⟩ := (mem_hidden sym).mp right
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj el
  obtain ⟨same,rfl⟩ := Prod.mk.inj er
  have cap := sl l.bag (by cases l <;> simp [GuideTree.bag,GuideTree.bags])
  have al := (child_valid vl.1 vl.2.1 inter_subset_left vl.2.2).2
  have ar : allows G U l.bag (row r) = true := by
    rw [same]
    exact (child_valid vr.1 vr.2.1 inter_subset_left vr.2.2).2
  refine (mem_hidden sym).mpr ⟨.fork l.bag l r,small_fork.mpr ⟨cap,sl,sr⟩,
    (valid_fork sym).mpr ⟨l.bag_subset_names.trans vl.1,vl,vr,al,ar,meet⟩,Prod.ext rfl ?_⟩
  change l.names ∪ r.names = l.bag ∪ (l.names ∪ r.names)
  exact (union_eq_right.mpr (l.bag_subset_names.trans subset_union_left)).symm

private theorem assemble_pieces (sym : ∀ x y, G x y = G y x)
    (inside : B ⊆ U) (cap : B.card ≤ k+1) (L : Finset (Area n))
    (parts : ∀ C ∈ L, C ∈ Guide.residual (induced G U) U B ∧ (B,B ∪ C) ∈ hidden G U k) :
    (B,B ∪ L.biUnion (fun C => C)) ∈ hidden G U k := by
  induction L using Finset.induction_on with
  | empty =>
    have m : (B,B) ∈ hidden G U k :=
      (mem_hidden sym).mpr ⟨.tip B,small_tip.mpr cap,Valid.tip inside,rfl⟩
    simpa using m
  | insert C L fresh ih =>
    obtain ⟨mc,hc⟩ := parts C (mem_insert_self _ _)
    have tail := ih (fun _ m => parts _ (mem_insert_of_mem m))
    have meet : (B ∪ C) ∩ (B ∪ L.biUnion (fun T => T)) ⊆ B := by
      intro x hx
      obtain ⟨a,b⟩ := mem_inter.mp hx
      by_cases off : x ∈ B
      · exact off
      obtain ⟨T,mt,xt⟩ := mem_biUnion.mp ((mem_union.mp b).resolve_left off)
      have eq := sideOf_eq_of_mem (induced_sym sym) off (residual_comp mc)
        (residual_comp (parts T (mem_insert_of_mem mt)).1) ((mem_union.mp a).resolve_left off) xt
      exact (fresh (eq.symm ▸ mt)).elim
    have eq : B ∪ (insert C L).biUnion (fun T => T) =
        (B ∪ C) ∪ (B ∪ L.biUnion (fun T => T)) := by
      ext x
      simp only [Finset.biUnion_insert,mem_union]
      tauto
    rw [eq]
    exact join_hidden sym hc tail meet

theorem pieces_iff (sym : ∀ x y, G x y = G y x) :
    (B,F) ∈ hidden G U k ↔ B ⊆ F ∧ F ⊆ U ∧ B.card ≤ k+1 ∧
      ∀ C ∈ Guide.residual (induced G U) U B, (C ∩ F).Nonempty →
        C ⊆ F ∧ (B,B ∪ C) ∈ hidden G U k := by
  constructor
  · intro m
    obtain ⟨g,sm,v,eq⟩ := (mem_hidden sym).mp m
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    refine ⟨g.bag_subset_names,v.1,sm g.bag (by cases g <;> simp [GuideTree.bag,GuideTree.bags]),?_⟩
    rintro C mc ⟨x,hx⟩
    obtain ⟨xc,xf⟩ := mem_inter.mp hx
    have sub : C ⊆ g.names := by
      obtain ⟨z,hz,ez⟩ := residual_comp mc
      have hit : x ∈ sideOf (induced G U) univ g.bag z := ez ▸ xc
      have off := (mem_sdiff.mp (sideOf_subset _ _ _ hit)).2
      intro y hy
      apply v.closedAt.spread_subset (subset_refl g.names)
      refine mem_spread.mpr ⟨x,mem_sdiff.mpr ⟨xf,off⟩,?_⟩
      rw [sideOf.same (induced_sym sym) hz hit,← ez]
      exact hy
    have closed : ClosedAt G U g.bag (g.bag ∪ C) := by
      intro a ha b e
      by_cases hb : b ∈ g.bag
      · exact mem_union_left _ hb
      obtain ⟨i,j⟩ := mem_sdiff.mp ha
      exact mem_union_right _ (sideOf_edge (induced_sym sym) e
        ((mem_union.mp i).resolve_left j) hb (residual_comp mc))
    have keep := union_subset g.bag_subset_names sub
    exact ⟨sub,(mem_hidden sym).mpr ⟨_,sm.project _,v.clip subset_union_left keep closed,
      (clip_row subset_union_left keep).symm⟩⟩
  rintro ⟨root,inside,cap,one⟩
  let L := (Guide.residual (induced G U) U B).filter fun C => (C ∩ F).Nonempty
  have eq : B ∪ L.biUnion (fun C => C) = F := by
    refine Subset.antisymm (union_subset root ?_) ?_
    · intro x hx
      obtain ⟨C,m,xc⟩ := mem_biUnion.mp hx
      obtain ⟨mc,hit⟩ := mem_filter.mp m
      exact (one C mc hit).1 xc
    intro x hx
    by_cases xb : x ∈ B
    · exact mem_union_left _ xb
    have mc := mem_residual (G := induced G U) (mem_sdiff.mpr ⟨inside hx,xb⟩)
    have hit : x ∈ sideOf (induced G U) univ B x := mem_sideOf_self xb
    exact mem_union_right _ (mem_biUnion.mpr ⟨_,mem_filter.mpr
      ⟨mc,x,mem_inter.mpr ⟨hit,hx⟩⟩,hit⟩)
  rw [← eq]
  refine assemble_pieces sym (root.trans inside) cap L ?_
  intro C m
  obtain ⟨mc,hit⟩ := mem_filter.mp m
  exact ⟨mc,(one C mc hit).2⟩

end HasseJump.Frontier.Detour.Leaf.Direction
