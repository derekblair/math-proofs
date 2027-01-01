import MathProofs.HasseJump.BagLeafRecover

/-! # Replacing the tips of a guide

Keep every fork at its original bag. A replacement tree at a tip must
contain the intersection with the parent in its root. Only edges of the
original graph are tested locally. The unchanged forks cover every added
edge of the completion.
-/

namespace HasseJump.Frontier.Detour.Leaf
open Finset Guide

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {P B : Area n}
  {d g l r : GuideTree n}

def forkBags : GuideTree n → Finset (Area n)
  | .tip _ => ∅
  | .fork W a b => insert W (forkBags a ∪ forkBags b)

def fillForks (G : Fin n → Fin n → Bool) (d : GuideTree n) (x y : Fin n) : Bool :=
  G x y || decide (x ≠ y ∧ ∃ W ∈ forkBags d, x ∈ W ∧ y ∈ W)

theorem fillForks_iff {x y : Fin n} :
    fillForks G d x y = true ↔ G x y = true ∨
      (x ≠ y ∧ ∃ W ∈ forkBags d, x ∈ W ∧ y ∈ W) := by
  simp [fillForks]

def fixForks (G : Fin n → Fin n → Bool) (k : ℕ) : GuideTree n → Area n → Option (GuideTree n)
  | .tip U, P => recoverAt G U (P ∩ U) k
  | .fork W a b, _ =>
    if W.card ≤ k+1 then
      match fixForks G k a W, fixForks G k b W with
      | some u, some v => some (.fork W u v)
      | _, _ => none
    else none

theorem fixForks_fork :
    fixForks G k (.fork B l r) P = some g ↔
      B.card ≤ k+1 ∧ ∃ a b, fixForks G k l B = some a ∧ fixForks G k r B = some b ∧
        GuideTree.fork B a b = g := by
  by_cases h : B.card ≤ k+1
  · cases el : fixForks G k l B <;> cases er : fixForks G k r B <;>
      simp [fixForks,h,el,er]
  simp [fixForks,h]

/-- A child need not cover every edge between its names. Preserve each
edge that was covered somewhere in the given subtree. -/
theorem fixForks_preserves (sym : ∀ x y, G x y = G y x) (link : d.Linked)
    (up : P ∩ d.names ⊆ d.bag) (h : fixForks G k d P = some g) :
    g.Linked ∧ g.names = d.names ∧ Small k g ∧ P ∩ g.names ⊆ g.bag ∧
      forkBags d ⊆ g.bags ∧
      ∀ W ∈ d.bags, ∀ x ∈ W, ∀ y ∈ W, G x y = true → ∃ Q ∈ g.bags, x ∈ Q ∧ y ∈ Q := by
  induction d generalizing P g with
  | tip U =>
    rw [fixForks] at h
    obtain ⟨l,all,c,s,a⟩ := recoverAt_some sym h
    refine ⟨l,all,s,by rw [all]; exact a,empty_subset _,?_⟩
    intro W m x hx y hy e
    rw [mem_singleton.mp m] at hx hy
    exact c x (all.symm ▸ hx) y (all.symm ▸ hy) e
  | fork W left right il ir =>
    obtain ⟨ll,lr,ul,ur,meet⟩ := link
    obtain ⟨w,a,b,ha,hb,rfl⟩ := fixForks_fork.mp h
    obtain ⟨la,na,sa,ua,fa,ea⟩ := il ll ul ha
    obtain ⟨lb,nb,sb,ub,fb,eb⟩ := ir lr ur hb
    have names : (GuideTree.fork W a b).names = (GuideTree.fork W left right).names := by
      rw [GuideTree.names,GuideTree.names,na,nb]
    have both : a.names ∩ b.names ⊆ W := by rw [na,nb]; exact meet
    refine ⟨⟨la,lb,ua,ub,both⟩,names,small_fork.mpr ⟨w,sa,sb⟩,?_,?_,?_⟩
    · rw [names]
      exact up
    · exact insert_subset_insert _ (union_subset_union fa fb)
    intro C m x hx y hy e
    rcases mem_insert.mp m with rfl | i
    · exact ⟨_,mem_insert_self _ _,hx,hy⟩
    rcases mem_union.mp i with j | j
    · obtain ⟨Q,mq,pair⟩ := ea C j x hx y hy e
      exact ⟨Q,mem_insert_of_mem (mem_union_left _ mq),pair⟩
    obtain ⟨Q,mq,pair⟩ := eb C j x hx y hy e
    exact ⟨Q,mem_insert_of_mem (mem_union_right _ mq),pair⟩

theorem fixForks_some (sym : ∀ x y, G x y = G y x) (link : d.Linked)
    (edges : d.Covers G) (h : fixForks G k d ∅ = some g) :
    g.Linked ∧ g.names = d.names ∧ g.Covers (fillForks G d) ∧ Small k g ∧
      forkBags d ⊆ g.bags := by
  obtain ⟨l,all,s,_,kept,old⟩ := fixForks_preserves (P := ∅) sym link (by simp) h
  refine ⟨l,all,?_,s,kept⟩
  intro x hx y hy e
  rcases fillForks_iff.mp e with hit | ⟨_,W,m,u,v⟩
  · obtain ⟨Q,m,u,v⟩ := edges x (all ▸ hx) y (all ▸ hy) hit
    exact old Q m x u y v hit
  exact ⟨W,kept m,u,v⟩

end HasseJump.Frontier.Detour.Leaf
