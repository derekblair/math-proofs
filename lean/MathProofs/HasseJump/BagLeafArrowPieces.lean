import MathProofs.HasseJump.BagLeafArrowAttach
import MathProofs.HasseJump.BagLeafSpread

/-! # Attaching each neutral component once

A local witness is available at some real bag for every name never
real. Even if different witnesses name different attachment bags,
a successful step takes only uncovered names off its bag.
-/

namespace HasseJump.Frontier.Detour.Leaf.Mark
open Finset Guide

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {U A B C F M : Area n}
  {g z h : GuideTree n} {x : Fin n}

/-- A choice for a name outside the retained tree. -/
def Piece (G : Fin n → Fin n → Bool) (U A : Area n) (k : ℕ) (g : GuideTree n)
    (x : Fin n) :=
  ∃ B ∈ g.bags,
    let C := sideOf (induced G U) univ B x
    Disjoint C g.names ∧ Disjoint C A ∧ (B,B ∪ C) ∈ hidden G U k

theorem untouched (sym : ∀ x y, G x y = G y x) (closed : ClosedAt G U M F)
    (off : x ∉ B) (fresh : x ∉ F) (eq : C = sideOf (induced G U) univ B x)
    (away : Disjoint C M) : Disjoint C F := by
  have guards : Select.Guards (induced G U) (C \ F) B := by
    intro i hi j hj edge
    by_cases jb : j ∈ B
    · exact .inr jb
    obtain ⟨ic,absent⟩ := mem_sdiff.mp hi
    have jc := sideOf_edge (induced_sym sym) edge ic jb
      ⟨x,mem_sdiff.mpr ⟨mem_univ _,off⟩,eq⟩
    have jf : j ∈ F := by
      by_contra miss
      exact hj (mem_sdiff.mpr ⟨jc,miss⟩)
    exact (absent (closed j (mem_sdiff.mpr ⟨jf,disjoint_left.mp away jc⟩) i
      (by rw [induced_sym sym]; exact edge))).elim
  have start : x ∈ C := by rw [eq]; exact mem_sideOf_self off
  have sub : C ⊆ C \ F :=
    eq.le.trans (Guide.Guards.confine guards (mem_sdiff.mpr ⟨start,fresh⟩) off)
  exact disjoint_left.mpr fun _ m => (mem_sdiff.mp (sub m)).2

structure Ready (G : Fin n → Fin n → Bool) (U A : Area n) (k : ℕ)
    (g z : GuideTree n) : Prop where
  grafts : Grafts A k g z
  linked : z.Linked
  inside : z.names ⊆ U
  base : g.names ⊆ z.names
  closed : ClosedAt G U g.names z.names
  cover : z.Covers G

theorem Ready.start (link : g.Linked) (sub : g.names ⊆ U) (cov : g.Covers G) :
    Ready G U A k g g := by
  have refl (t : GuideTree n) : Grafts A k t t := by
    induction t with
    | tip => exact .tip _
    | fork _ _ _ l r => exact .fork l r
  exact ⟨refl g,link,sub,subset_rfl,fun _ hx => ((mem_sdiff.mp hx).2 (mem_sdiff.mp hx).1).elim,cov⟩

theorem Ready.extend (sym : ∀ x y, G x y = G y x)
    (p : Ready G U A k g z) (host : B ∈ g.bags) (v : Valid G U h)
    (root : h.bag = B) (sm : Small k h) (mask : h.names ∩ A ⊆ B)
    (meet : z.names ∩ h.names ⊆ B) :
    Ready G U A k g (spliceAt B h z) ∧
      (spliceAt B h z).names = z.names ∪ h.names := by
  have joined := spliceAt_spec p.linked v.2.1 meet root.symm.le
    ⟨B,p.grafts.subset host,subset_rfl⟩
  have up := GuideTree.subset_names_of_bag host
  have new : ClosedAt G U g.names h.names := by
    intro i hi
    obtain ⟨a,b⟩ := mem_sdiff.mp hi
    exact v.closedAt i (mem_sdiff.mpr ⟨a,fun j => b (up (root ▸ j))⟩)
  refine ⟨⟨insert_piece p.grafts p.linked host sm mask,joined.linked,?_,?_,?_,?_⟩,joined.names⟩
  · rw [joined.names]; exact union_subset p.inside v.1
  · rw [joined.names]; exact p.base.trans subset_union_left
  · rw [joined.names]
    intro i hi j e
    obtain ⟨a,b⟩ := mem_sdiff.mp hi
    rcases mem_union.mp a with y | y
    · exact mem_union_left _ (p.closed i (mem_sdiff.mpr ⟨y,b⟩) j e)
    exact mem_union_right _ (new i (mem_sdiff.mpr ⟨y,b⟩) j e)
  intro i hi j hj edge
  rw [joined.names] at hi hj
  rw [joined.bags]
  have sub := union_subset p.inside v.1
  have e := induced_iff.mpr ⟨sub hi,sub hj,edge⟩
  by_cases a : i ∈ z.names
  · by_cases b : j ∈ z.names
    · obtain ⟨W,m,pair⟩ := p.cover i a j b edge
      exact ⟨W,mem_union_left _ m,pair⟩
    have jh := (mem_union.mp hj).resolve_left b
    have ih := new j (mem_sdiff.mpr ⟨jh,fun t => b (p.base t)⟩) i
      (by rw [induced_sym sym]; exact e)
    obtain ⟨W,m,pair⟩ := v.covers sym i ih j jh edge
    exact ⟨W,mem_union_right _ m,pair⟩
  have ih := (mem_union.mp hi).resolve_left a
  have jh := new i (mem_sdiff.mpr ⟨ih,fun t => a (p.base t)⟩) j e
  obtain ⟨W,m,pair⟩ := v.covers sym i ih j jh edge
  exact ⟨W,mem_union_right _ m,pair⟩

theorem Ready.next (sym : ∀ x y, G x y = G y x)
    (p : Ready G U A k g z) (fresh : x ∉ z.names) (piece : Piece G U A k g x) :
    ∃ w, Ready G U A k g w ∧ z.names ⊆ w.names ∧ x ∈ w.names := by
  obtain ⟨B,host,apart,away,hit⟩ := piece
  let C := sideOf (induced G U) univ B x
  have off : x ∉ B := fun i => fresh (p.base (GuideTree.subset_names_of_bag host i))
  have free : Disjoint C z.names := untouched sym p.closed off fresh rfl apart
  obtain ⟨h,sm,v,eq⟩ := (mem_hidden sym).mp hit
  have root : h.bag = B := (Prod.mk.inj eq).1.symm
  have names : h.names = B ∪ C := (Prod.mk.inj eq).2.symm
  have mask : h.names ∩ A ⊆ B := by
    rw [names]
    intro i m
    obtain ⟨a,b⟩ := mem_inter.mp m
    exact (mem_union.mp a).resolve_right fun c => disjoint_left.mp away c b
  have meet : z.names ∩ h.names ⊆ B := by
    rw [names]
    intro i m
    obtain ⟨a,b⟩ := mem_inter.mp m
    exact (mem_union.mp b).resolve_right fun c => disjoint_left.mp free c a
  obtain ⟨next,all⟩ := p.extend sym host v root sm mask meet
  exact ⟨_,next,by rw [all]; exact subset_union_left,by
    rw [all,names]
    exact mem_union_right _ (mem_union_right _ (mem_sideOf_self off))⟩

end HasseJump.Frontier.Detour.Leaf.Mark
