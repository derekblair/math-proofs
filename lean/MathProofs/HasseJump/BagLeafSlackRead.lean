import MathProofs.HasseJump.BagLeafSlackGuide
import MathProofs.HasseJump.BagSelectGlobal

/-! # Projecting one feasible decomposition onto every bounded-adhesion guide

At each guide node, add the local private count to the two rounded
child counts and round once at the outgoing mask. Even with both
children active throughout, the resulting count fits at every node.
The same decomposition works for all guides and adhesion bounds.
This concerns the loads of one projected bag at a time.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Slack
open Finset Guide Select

variable {n a k K : ℕ} {G : Fin n → Fin n → Bool} {W P : Area n} {d : GuideTree n}

def read (a K : ℕ) (W : Area n) : GuideTree n → Area n → ℕ
  | .tip U, P =>
    roundUp a (K-(W ∩ (P ∩ U)).card) (amount W U (P ∩ U))
  | .fork U l r, P =>
    roundUp a (K-(W ∩ (P ∩ U)).card) (amount W U (P ∩ U) + read a K W l U + read a K W r U)

theorem Step.total {c b i : ℕ} (h : Step a K c b i) : c + roundUp a (K-c) i ≤ K := by
  have fit := h.fits
  have le := (mem_loads.mp h.allowed).1
  omega

theorem read_bounds (link : d.Linked) (ok : Composes a K W d P) :
    amount W d.names (P ∩ d.bag) ≤ read a K W d P ∧
    read a K W d P ∈ loads a (K-(W ∩ (P ∩ d.bag)).card) ∧
    read a K W d P ≤ offer a K W d P ∧
    (W ∩ (P ∩ d.bag)).card + read a K W d P ≤ K := by
  induction d generalizing P with
  | tip U =>
    rw [Composes] at ok
    exact ⟨ok.lower,ok.allowed,ok.upper,ok.total⟩
  | fork U l r il ir =>
    rw [Composes] at ok
    obtain ⟨step,hl,hr⟩ := ok
    obtain ⟨loL,_,hiL,_⟩ := il link.1 hl
    obtain ⟨loR,_,hiR,_⟩ := ir link.2.1 hr
    have h := step _ _ hiL hiR
    refine ⟨?_,h.allowed,h.upper,h.total⟩
    rw [GuideTree.bag,fork_amount W P link]
    exact (Nat.add_le_add (Nat.add_le_add le_rfl loL) loR).trans h.lower

theorem read_root (linked : OpenLinked G W) (fit : W.card ≤ K)
    (link : d.Linked) (all : d.names = univ) (edges : d.Covers G)
    (small : ∀ S ∈ adhesions d ∅, S.card ≤ a) :
    Composes a K W d ∅ ∧ W.card ≤ read a K W d ∅ ∧ read a K W d ∅ ∈ loads a K := by
  have inside : d.Inside G ∅ := fun x hx y e =>
    edges x (mem_sdiff.mp hx).1 y (by rw [all]; exact mem_univ _) e
  have ok := composes linked fit link (by simp) inside small
  obtain ⟨lo,m,_,_⟩ := read_bounds link ok
  refine ⟨ok,?_,?_⟩
  · simpa only [amount,all,inter_univ,empty_inter,sdiff_empty] using lo
  simpa only [empty_inter,inter_empty,card_empty,Nat.sub_zero] using m

theorem all_guides (sym : ∀ x y, G x y = G y x)
    (width : TreewidthLE (fun x y => G x y = true) k) :
    ∃ g, Fatness.Feasible G k g ∧ ∀ W ∈ g.bags, OpenLinked G W ∧
      ∀ (d : GuideTree n) (a : ℕ), d.Linked → d.names = univ → d.Covers G →
        (∀ S ∈ adhesions d ∅, S.card ≤ a) →
        Composes a (k+1) W d ∅ ∧ W.card ≤ read a (k+1) W d ∅ ∧
          read a (k+1) W d ∅ ∈ loads a (k+1) := by
  obtain ⟨g,f,linked⟩ := Fatness.all_openLinked (k := k) sym
    (Fatness.from_treewidth (fun _ _ e => e) width)
  refine ⟨g,f,fun W m => ⟨linked W m,?_⟩⟩
  intro d a link all edges small
  exact read_root (linked W m) (f.2.2.2 W m) link all edges small

end HasseJump.Frontier.Detour.Leaf.Port.Slack
