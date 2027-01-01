import MathProofs.HasseJump.BagLeafWeaveBranch
import MathProofs.HasseJump.BagLeafPriceGuide
import MathProofs.HasseJump.BagLeafComposeGuide
import MathProofs.HasseJump.BagLeafGuideProject

/-! # Realizing all three budgets at each occurrence of a guide fork -/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
open Finset Guide

open Slack Select.Fatness

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {P A U W : Area n}
  {g d l r : GuideTree n}

def limit (k : ℕ) (d : GuideTree n) (P : Area n) (W : Area n) :=
  Price.budget (k+1) W d P

def goal (k : ℕ) (d : GuideTree n) (P : Area n) (g : GuideTree n) :=
  profile (P ∩ d.bag) (limit k d P) g

theorem room_at (h : Price.Rounds G (k+1) W (.fork U l r) P) :
    Room (site G k (Price.price G) P U l r) (W ∩ U)
      (limit k l U W) (limit k r U W) (limit k (.fork U l r) P W) := by
  intro p q a b
  rw [Price.Rounds] at h
  have step := h.1 _ _ a b
  have eq := restrict_mask W (show P ∩ U ⊆ U from inter_subset_right)
  constructor
  · have f := step.fits
    have t := card_sdiff_add_card_inter (W ∩ U) (P ∩ U)
    rw [eq] at t
    unfold amount at f
    change (W ∩ U).card + load p + load q ≤ k+1
    omega
  simp only [site,rounded,eq]
  exact step.upper

theorem copy_profile (sub : A ⊆ U) (g : GuideTree n) :
    profile A (fun W => (W \ A).card) (Select.Fatness.copy U ∅ g) =
      profile A (fun W => amount W U A) g := by
  induction g with
  | tip B =>
    simp only [Select.Fatness.copy,inter_empty,union_empty,profile,restrict_mask _ sub,amount]
  | fork B l r il ir =>
    rw [Select.Fatness.copy,inter_empty,union_empty,profile,profile,il,ir,
      copy_names,copy_names,union_empty,restrict_mask _ sub,
      restrict_prune (g := l) sub,restrict_prune (g := r) sub]
    rfl

theorem leaf_limit (g : GuideTree n) (P U : Area n) (k : ℕ) :
    Raises (profile (P ∩ U) (fun W => (W \ (P ∩ U)).card) (Select.Fatness.copy U ∅ g))
      (goal k (.tip U) P g) := by
  rw [copy_profile inter_subset_right]
  exact profile_mono _ fun W _ => le_reserve (W \ U).card (k+1-W.card) (amount W U (P ∩ U))

theorem valid_global (link : g.Linked) (all : g.names = univ) (edges : g.Covers G) :
    Valid G univ g := by
  refine ⟨subset_univ _,link,?_⟩
  intro x hx y e
  exact edges x (mem_sdiff.mp hx).1 y (all.symm ▸ mem_univ y) (induced_iff.mp e).2.2

theorem copy_covers (all : g.names = univ) (edges : g.Covers G) (U : Area n) :
    (Select.Fatness.copy U ∅ g).Covers G := by
  intro x hx y hy e
  rw [copy_names,union_empty,all,univ_inter] at hx hy
  obtain ⟨Q,m,a,b⟩ := edges x (all.symm ▸ mem_univ x) y (all.symm ▸ mem_univ y) e
  obtain ⟨R,j,keep⟩ := copy_bags U ∅ m
  rw [union_empty] at keep
  exact ⟨R,j,keep (mem_inter.mpr ⟨a,hx⟩),keep (mem_inter.mpr ⟨b,hy⟩)⟩

end HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
