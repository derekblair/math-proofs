import MathProofs.HasseJump.BagLeafWeaveFeed

/-! # Testing a given realization by reading its actual forks -/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
open Finset Guide

variable {n k i : ℕ} {U A B C : Area n} {s t : Target n} {g l r : GuideTree n}

def accepts (U A : Area n) (k : ℕ) (B : Area n) (s : Target n) :=
  decide (B ∈ choices U A k s.mask (load (some s)))

def atFork (L R : Target n → Bool) : Target n → Bool
  | .tip _ _ => false
  | .fork C j a b => (L a && R b) || (L (.fork C j a b) && R (.tip ∅ 0))

def detect (U A : Area n) (k : ℕ) : GuideTree n → Target n → Bool
  | .tip B, s => match s with
    | .tip _ _ => accepts U A k B s
    | .fork _ _ _ _ => false
  | .fork B l r, s =>
    (decide (B = l.bag ∧ (∀ W ∈ r.bags, W.card ≤ k+1) ∧ r.names ∩ A ⊆ B) &&
      detect U A k l s) ||
    (accepts U A k B s && atFork (detect U A k l) (detect U A k r) s)

theorem detect_sound (h : detect U A k g s = true) : Realizes U A k s g := by
  induction g generalizing s with
  | tip B =>
    cases s with
    | tip C i => exact ⟨_,.tip _ _,.tip (of_decide_eq_true h)⟩
    | fork => cases h
  | fork B l r il ir =>
    rw [detect,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.and_eq_true] at h
    rcases h with ⟨⟨rfl,sm,off⟩,a⟩|⟨ch,b⟩
    · exact (il a).hide sm off
    have c := of_decide_eq_true ch
    cases s with
    | tip => cases b
    | fork C i a d =>
      simp only [atFork,Bool.or_eq_true,Bool.and_eq_true] at b
      rcases b with ⟨p,q⟩|⟨p,q⟩
      · exact pair c (il p) (ir q)
      exact again c (il p) (ir q)

theorem detect_complete (h : Realizes U A k s g) : detect U A k g s = true := by
  obtain ⟨_,e,f⟩ := h
  induction f generalizing s with
  | tip c =>
    cases e
    exact decide_eq_true c
  | fork c _ _ il ir =>
    rw [detect,Bool.or_eq_true]
    right
    cases e with
    | fork a b =>
      rw [Bool.and_eq_true,atFork,Bool.or_eq_true,Bool.and_eq_true]
      exact ⟨decide_eq_true c,.inl ⟨il a,ir b⟩⟩
    | more a =>
      simp only [Bool.and_eq_true,atFork,Bool.or_eq_true]
      exact ⟨decide_eq_true c,.inr ⟨il a,ir (.tip _ _)⟩⟩
  | hide _ sm off ih =>
    rw [detect,Bool.or_eq_true,Bool.and_eq_true]
    exact .inl ⟨decide_eq_true ⟨rfl,sm,off⟩,ih e⟩

theorem detect_iff : detect U A k g s = true ↔ Realizes U A k s g :=
  ⟨detect_sound,detect_complete⟩

end HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
