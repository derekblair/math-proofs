import MathProofs.HasseJump.BagLeafLayoutParts

/-! # The converse width bound at an eligible split

Work over a set of distinct components, so each open vertex is
introduced just once. All local trees have a host for the same
completed separator. Doubling that host between consecutive trees
preserves binary branching and every witnessed edge.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Price.Nested
open Finset Guide Select

variable {n k : ℕ} {H : Fin n → Fin n → Bool} {U X E : Area n}
  {T : Finset (Area n)}

def residualParts (H : Fin n → Fin n → Bool) (U X : Area n) :=
  (U \ X).image (liveSide H (U \ X))

structure Collected (H : Fin n → Fin n → Bool) (X : Area n) (k : ℕ)
    (T : Finset (Area n)) (g : GuideTree n) : Prop where
  linked : g.Linked
  small : Small k g
  top : g.bag = X
  inside : ∀ x ∈ g.names, x ∈ X ∨ ∃ C ∈ T, x ∈ C
  cover : ∀ C ∈ T, ∀ i ∈ X ∪ C, ∀ j ∈ X ∪ C, H i j = true →
    ∃ B ∈ g.bags, i ∈ B ∧ j ∈ B

theorem collect_parts (sym : ∀ i j, H i j = H j i) (size : X.card ≤ k+1)
    (child : ∀ C ∈ residualParts H U X, ∃ g, LocalPiece (saturate H X) k (X ∪ C) X g)
    (sub : T ⊆ residualParts H U X) : ∃ g, Collected H X k T g := by
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨.tip X,trivial,small_tip.mpr size,rfl,fun _ m => .inl m,
      fun _ h => (notMem_empty _ h).elim⟩
  | @insert C T fresh ih =>
    obtain ⟨g,p⟩ := ih ((subset_insert _ _).trans sub)
    have mc := sub (mem_insert_self C T)
    obtain ⟨h,q⟩ := child C mc
    have common : g.names ∩ h.names ⊆ X := by
      intro i mi
      obtain ⟨old,new⟩ := mem_inter.mp mi
      rw [q.names] at new
      rcases mem_union.mp new with m | m
      · exact m
      rcases p.inside i old with x | ⟨D,md,id⟩
      · exact x
      have ne : C ≠ D := fun eq => fresh (eq.symm ▸ md)
      obtain ⟨v,mv,ev⟩ := mem_image.mp mc
      obtain ⟨u,mu,eu⟩ := mem_image.mp (sub (mem_insert_of_mem md))
      have apart := live_apart sym mv mu (H := H)
        (fun same => ne (ev.symm.trans (same.trans eu)))
      exact (disjoint_left.mp apart (ev.symm ▸ m) (eu.symm ▸ id)).elim
    have up : X ⊆ h.bag := fun i mi => q.up (mem_inter.mpr ⟨mi,mem_union_left _ mi⟩)
    refine ⟨.fork X g h,⟨p.linked,q.linked,inter_subset_left.trans p.top.ge,
      inter_subset_left.trans up,common⟩,small_fork.mpr ⟨size,p.small,q.small⟩,rfl,?_,?_⟩
    · intro i mi
      rcases mem_union.mp mi with a | rest
      · exact .inl a
      rcases mem_union.mp rest with old | new
      · rcases p.inside i old with x | ⟨D,md,hit⟩
        · exact .inl x
        exact .inr ⟨D,mem_insert_of_mem md,hit⟩
      rw [q.names] at new
      exact (mem_union.mp new).imp_right (fun m => ⟨C,mem_insert_self _ _,m⟩)
    intro D md i mi j mj edge
    rcases mem_insert.mp md with rfl | old
    · obtain ⟨B,mb,pair⟩ := q.covers i (q.names.symm ▸ mi) j (q.names.symm ▸ mj)
        (saturate_iff.mpr (.inl edge))
      exact ⟨B,mem_insert_of_mem (mem_union_right _ mb),pair⟩
    obtain ⟨B,mb,pair⟩ := p.cover D old i mi j mj edge
    exact ⟨B,mem_insert_of_mem (mem_union_left _ mb),pair⟩

theorem child_edge (ne : (residualParts H U X).Nonempty)
    {i j : Fin n} (mi : i ∈ U) (mj : j ∈ U) (e : H i j = true) :
    ∃ C ∈ residualParts H U X, i ∈ X ∪ C ∧ j ∈ X ∪ C := by
  by_cases a : i ∈ X
  · by_cases b : j ∈ X
    · obtain ⟨C,m⟩ := ne
      exact ⟨C,m,mem_union_left _ a,mem_union_left _ b⟩
    have q := mem_sdiff.mpr ⟨mj,b⟩
    exact ⟨_,mem_image.mpr ⟨j,q,rfl⟩,mem_union_left _ a,
      mem_union_right _ ((mem_liveSide q).mpr ⟨q,.inl rfl⟩)⟩
  have p := mem_sdiff.mpr ⟨mi,a⟩
  refine ⟨_,mem_image.mpr ⟨i,p,rfl⟩,mem_union_right _ ((mem_liveSide p).mpr ⟨p,.inl rfl⟩),?_⟩
  by_cases b : j ∈ X
  · exact mem_union_left _ b
  exact mem_union_right _ ((mem_liveSide p).mpr ⟨mem_sdiff.mpr ⟨mj,b⟩,.inr (.edge e)⟩)

theorem Eligible.width (h : Eligible H U X E) (sym : ∀ i j, H i j = H j i) :
    TreewidthLE (fun i j => induced H U i j = true) k ↔ ∀ r ∈ U \ X,
      TreewidthLE (fun i j => induced (saturate H X) (retain H U X r) i j = true) k := by
  constructor
  · intro w r mr
    obtain ⟨_,d⟩ := h.donors sym mr
    exact (d.projection sym).model.width (induced_sym sym) w
  intro widths
  have child (C : Area n) (m : C ∈ residualParts H U X) :
      ∃ g, LocalPiece (saturate H X) k (X ∪ C) X g := by
    obtain ⟨v,mv,rfl⟩ := mem_image.mp m
    exact localPiece_of_width (widths v mv) (fun _ ma _ mb ne =>
      saturate_iff.mpr (.inr ⟨(mem_inter.mp ma).1,(mem_inter.mp mb).1,ne⟩))
  have many : 1 < (fullParts H U X).card := (max_le_iff.mp h.count).1
  obtain ⟨C,mc,_⟩ := one_lt_card.mp many
  have hit : C ∈ residualParts H U X := (mem_filter.mp mc).1
  obtain ⟨t,pt⟩ := child C hit
  have up : X ⊆ t.bag := fun _ m => pt.up (mem_inter.mpr ⟨m,mem_union_left _ m⟩)
  have size := (card_le_card up).trans (pt.small t.bag (root_mem_bags t))
  obtain ⟨g,p⟩ := collect_parts sym size child subset_rfl
  obtain ⟨s,link,names,small,keep⟩ := restore_isolates p.linked p.small univ
  rw [union_eq_right.mpr (subset_univ _)] at names
  have cov : s.Covers (induced H U) := by
    intro i _ j _ e
    obtain ⟨mi,mj,edge⟩ := induced_iff.mp e
    obtain ⟨D,md,di,dj⟩ := child_edge ⟨C,hit⟩ mi mj edge
    obtain ⟨B,mb,pair⟩ := p.cover D md i di j dj edge
    exact ⟨B,keep mb,pair⟩
  obtain ⟨T,_⟩ := GuideTree.decomposition (R := fun i j => induced H U i j = true)
    (fun _ _ e => e) link names cov small
  exact ⟨T⟩

end HasseJump.Frontier.Detour.Leaf.Port.Price.Nested
