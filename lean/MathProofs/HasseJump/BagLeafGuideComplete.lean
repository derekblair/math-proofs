import MathProofs.HasseJump.BagLeafGuide
import MathProofs.HasseJump.BagLeafGuideProject
import MathProofs.HasseJump.BagProfilePivot

/-! # Exact scope of keeping guide forks fixed

The completed graph forces every fork bag into a bag of any decomposition.
Each tip can use a different rooting of that same decomposition to obtain
its interface. Only existence of the projection is used for completeness.
The executable search never needs a global decomposition as input.
-/

namespace HasseJump.Frontier.Detour.Leaf
open Finset Guide

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {P : Area n} {d g : GuideTree n}

theorem fixForks_complete (sym : ∀ x y, G x y = G y x) (link : g.Linked)
    (all : g.names = univ) (edges : g.Covers G) (small : Small k g)
    (parent : ∃ W ∈ g.bags, P ⊆ W)
    (hosts : ∀ B ∈ forkBags d, ∃ W ∈ g.bags, B ⊆ W) :
    ∃ t, fixForks G k d P = some t := by
  induction d generalizing P with
  | tip U =>
    obtain ⟨W,m,sub⟩ := parent
    obtain ⟨t,l,names,c,s,up⟩ := project_from_bag link all edges small m sub U
    rw [fixForks]
    exact recoverAt_exists sym l names c s up
  | fork B l r il ir =>
    have here := hosts B (mem_insert_self _ _)
    obtain ⟨a,ha⟩ := il here (fun _ m => hosts _ (mem_insert_of_mem (mem_union_left _ m)))
    obtain ⟨b,hb⟩ := ir here (fun _ m => hosts _ (mem_insert_of_mem (mem_union_right _ m)))
    obtain ⟨W,m,sub⟩ := here
    exact ⟨_,fixForks_fork.mpr ⟨(card_le_card sub).trans (small _ m),a,b,ha,hb,rfl⟩⟩

theorem fork_hosts (link : g.Linked) (all : g.names = univ)
    (edges : g.Covers (fillForks G d)) (small : Small k g) :
    ∀ B ∈ forkBags d, ∃ W ∈ g.bags, B ⊆ W := by
  obtain ⟨T,labels⟩ := GuideTree.decomposition (R := fun x y => fillForks G d x y = true)
    (fun _ _ e => e) link all edges small
  intro B m
  rcases B.eq_empty_or_nonempty with eq | ne
  · rw [eq]
    exact ⟨g.bag,GuideTree.bag_at (GuideTree.at_nil g),empty_subset _⟩
  have cl : Exact.Completion.CliqueOn (Profile.together T) B := by
    intro x a y b
    by_cases eq : x = y
    · subst y
      exact ⟨T.home x,T.occurs x,T.occurs x⟩
    exact T.edge x y (fillForks_iff.mpr (.inr ⟨eq,B,m,a,b⟩))
  obtain ⟨i,sub⟩ := Profile.clique_bag T cl ne
  exact ⟨_,labels i,sub⟩

theorem fixForks_iff (sym : ∀ x y, G x y = G y x)
    (link : d.Linked) (all : d.names = univ) (edges : d.Covers G) :
    (∃ g, fixForks G k d ∅ = some g) ↔ TreewidthLE (fun x y => fillForks G d x y = true) k := by
  constructor
  · rintro ⟨g,h⟩
    obtain ⟨l,names,c,s,_⟩ := fixForks_some sym link edges h
    obtain ⟨T,_⟩ := GuideTree.decomposition (R := fun x y => fillForks G d x y = true)
      (fun _ _ e => e) l (names.trans all) c s
    exact ⟨T⟩
  intro width
  obtain ⟨g,l,names,c,s⟩ := Select.Fatness.from_treewidth (G := fillForks G d)
    (fun _ _ e => e) width
  have old : g.Covers G := c.mono fun _ _ _ _ h => fillForks_iff.mpr (.inl h)
  exact fixForks_complete sym l names old s
    ⟨g.bag,GuideTree.bag_at (GuideTree.at_nil g),empty_subset _⟩ (fork_hosts l names c s)

theorem fillForks_eq (cl : ∀ W ∈ forkBags d, ∀ x ∈ W, ∀ y ∈ W, x ≠ y → G x y = true) :
    fillForks G d = G := by
  funext x y
  apply Bool.eq_iff_iff.mpr
  rw [fillForks_iff]
  refine ⟨?_,Or.inl⟩
  rintro (e | ⟨ne,W,m,a,b⟩)
  · exact e
  exact cl W m x a y b ne

theorem fixForks_cliques (sym : ∀ x y, G x y = G y x)
    (link : d.Linked) (all : d.names = univ) (edges : d.Covers G)
    (cl : ∀ W ∈ forkBags d, ∀ x ∈ W, ∀ y ∈ W, x ≠ y → G x y = true) :
    (∃ g, fixForks G k d ∅ = some g) ↔ TreewidthLE (fun x y => G x y = true) k := by
  simpa only [fillForks_eq cl] using (fixForks_iff (k := k) sym link all edges)

end HasseJump.Frontier.Detour.Leaf
