import MathProofs.HasseJump.BagLeafComposeInput
import MathProofs.HasseJump.BagLeafComposeLift
import MathProofs.HasseJump.BagLeafTwoSides

/-! # Composition with either supplied input

Choose one local tree before seeing the supplied witness. For every
realization of that input, align the two and keep the bags of each
as subsets, with a saving for every original input fork. The trees
for the two choices of input need not be the same.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior
open Finset Guide

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {U L A B D : Area n}
  {c : Config n} {pool : List (Cell n)} {v : Cell n} {s t a : Target n}

def AcceptsInput (G : Fin n → Fin n → Bool) (U A B : Area n) (k : ℕ) (s : Target n) :=
  ∃ h : GuideTree n, h.bag = B ∧ h.names = U ∧ h.Linked ∧ h.Covers G ∧ Small k h ∧
    ∀ (L : Area n) (g : GuideTree n), L ∩ U ⊆ A → Split G L U →
      Realizes L A k s g → g.Linked → g.names = L → g.Covers G →
      ∃ z : GuideTree n, z.bag = g.bag ∪ B ∧ z.names = L ∪ U ∧ z.Linked ∧ z.Covers G ∧
        Small k z ∧ Keeps g z ∧ Keeps h z ∧ forks z + volume s ≤ forks g + forks h

theorem accepts_expansion (sym : ∀ i j, G i j = G j i) (e : Expansion s a) (m : Mate k a t)
    (hit : B ∈ Leaf.roots G U A k t) : AcceptsInput G U A B k s := by
  obtain ⟨h,p,link,names,cover,rfl⟩ := (Leaf.mem_roots sym).mp hit
  have sm : Small k h := by
    obtain ⟨_,_,f⟩ := p
    exact f.small
  refine ⟨h,rfl,names,link,cover,sm,?_⟩
  intro L g share cut f l n c
  obtain ⟨z,root,all,linked,small,x,y,cost⟩ := synchronize_supply e m f p l link
    (by rw [n,names]; exact share)
  exact ⟨z,root,by rw [all,n,names],linked,join_cover cut n c names cover all x y,small,x,y,cost⟩

theorem compose_inputs (sym : ∀ i j, c.graph i j = c.graph j i) (cap : c.cap = k+1)
    (hit : v ∈ roots c pool s t) :
    AcceptsInput c.graph c.localBag c.first v.bag k s ∧
      AcceptsInput c.graph c.localBag c.second v.bag k t ∧
      v.bag ∈ Leaf.roots c.graph c.localBag c.outgoing k v.out.target := by
  obtain ⟨_,_,_,_,_,_,ea,eb,ma,mb,fa,fb,out⟩ := projected_roots sym cap hit
  exact ⟨accepts_expansion sym ea ma fa,accepts_expansion sym eb mb fb,out⟩

theorem AcceptsInput.union (m : AcceptsInput G U A B k s) (sym : ∀ i j, G i j = G j i)
    (share : L ∩ U ⊆ A) (cut : Split G L U) (hit : D ∈ Leaf.roots G L A k s) :
    D ∪ B ∈ jointRoots G L U k := by
  obtain ⟨_,_,_,_,_,_,extend⟩ := m
  obtain ⟨g,f,l,n,c,rfl⟩ := (Leaf.mem_roots sym).mp hit
  obtain ⟨z,root,names,link,cover,small,_⟩ := extend L g share cut f l n c
  exact (mem_jointRoots sym cut).mpr ⟨z,link,names,cover,small,root⟩

end HasseJump.Frontier.Detour.Leaf.Port.Interior
