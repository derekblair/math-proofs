import MathProofs.HasseJump.BagExact
import MathProofs.HasseJump.BagGuideTree

/-! # A binary starting tree for the bag size minimization

At the requested width the exact schedule gives two regions at each fork.
Their intersection and the two child interfaces are precisely the three
local conditions for linked occurrences. Discard the routing lists and
keep the set of names at each position, including empty bags.
-/

namespace HasseJump.Frontier.Detour.Select.Fatness
open Finset Guide

variable {n k f : ℕ} {G : Fin n → Fin n → Bool} {H : Fin n → Fin n → Prop}
  {s : Schedule (Fin n)} {U : Area n}

def scheduleTree : Schedule (Fin n) → GuideTree n
  | .tip b => .tip b.toFinset
  | .fork b _ l r => .fork b.toFinset (scheduleTree l) (scheduleTree r)

theorem scheduleTree_bag (s : Schedule (Fin n)) :
    (scheduleTree s).bag = s.root.toFinset := by cases s <;> rfl

theorem scheduleTree_small (fit : s.Fits k f) :
    ∀ W ∈ (scheduleTree s).bags, W.card ≤ k := by
  induction s generalizing f with
  | tip b =>
    rw [Schedule.Fits] at fit
    intro W m
    rw [show W = b.toFinset from mem_singleton.mp m]
    exact (List.toFinset_card_le b).trans fit.1
  | fork b _ l r il ir =>
    rw [Schedule.Fits] at fit
    obtain ⟨bound,i,j,_,left,right⟩ := fit
    intro W m
    rw [scheduleTree, GuideTree.bags] at m
    rcases mem_insert.mp m with rfl | m
    · exact (List.toFinset_card_le b).trans bound
    rcases mem_union.mp m with a | a
    · exact il left W a
    exact ir right W a

theorem scheduleTree_regions (sub : ∀ x y, G x y = true → H x y) (good : Regions H s U) :
    (scheduleTree s).Linked ∧ (scheduleTree s).names = U ∧ (scheduleTree s).Covers G := by
  induction good with
  | @leaf b _ _ eq =>
    refine ⟨trivial,eq,?_⟩
    exact fun _ x _ y _ => ⟨b.toFinset,mem_singleton_self _,x,y⟩
  | @join b _ l r D X L R _ bx _ xd cover meet edge _ bl _ br il ir =>
    obtain ⟨ll,nl,el⟩ := il
    obtain ⟨lr,nr,er⟩ := ir
    rw [scheduleTree, bx]
    have names : (GuideTree.fork X (scheduleTree l) (scheduleTree r)).names = D := by
      rw [GuideTree.names,nl,nr,cover,union_eq_right.mpr xd]
    refine ⟨?_,names,?_⟩
    · rw [GuideTree.Linked, nl, nr, scheduleTree_bag, scheduleTree_bag]
      refine ⟨ll,lr,?_,?_,meet⟩
      · rw [inter_comm]
        exact fun x m => List.mem_toFinset.mpr (bl x m)
      rw [inter_comm]
      exact fun x m => List.mem_toFinset.mpr (br x m)
    intro x mx y my e
    rw [names] at mx my
    rw [GuideTree.bags]
    rcases edge x mx y my (sub x y e) with ⟨a,c⟩ | ⟨a,c⟩
    · rw [← nl] at a c
      obtain ⟨Z,m,ends⟩ := el x a y c e
      exact ⟨Z,mem_insert_of_mem (mem_union_left _ m),ends⟩
    rw [← nr] at a c
    obtain ⟨Z,m,ends⟩ := er x a y c e
    exact ⟨Z,mem_insert_of_mem (mem_union_right _ m),ends⟩

/-- The exact schedule supplies a finite binary witness at the original width. -/
theorem from_treewidth (sub : ∀ x y, G x y = true → H x y) (width : TreewidthLE H k) :
    ∃ g : GuideTree n, g.Linked ∧ g.names = univ ∧ g.Covers G ∧
      ∀ W ∈ g.bags, W.card ≤ k+1 := by
  obtain ⟨s,h,fit,_⟩ := Exact.schedule width
  obtain ⟨link,names,edges⟩ := scheduleTree_regions sub h
  exact ⟨scheduleTree s,link,names,edges,scheduleTree_small fit⟩

end HasseJump.Frontier.Detour.Select.Fatness
