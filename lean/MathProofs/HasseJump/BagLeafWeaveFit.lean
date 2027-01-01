import MathProofs.HasseJump.BagLeafWeaveAdapt

/-! # An executable lift for comparison and for requested expansions -/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
open Finset Guide

variable {n k : ℕ} {U A : Area n} {s t : Target n} {g : GuideTree n}

theorem can_carry (f : Realizes U A k s g)
    (top : ∀ {z}, Core U A k s z → Can U A k t z)
    (push : ∀ {C i a b D x y}, s = .fork C i a b → D ∈ choices U A k C i →
      Realizes U A k t x → Realizes U A k (.tip ∅ 0) y → Realizes U A k t (.fork D x y)) :
    Can U A k t g := by
  refine peel (P := Can U A k t) f top ?_ ?_
  · intro x y _ sm off ih
    apply can_below ih
    intro z p m
    rw [← m.root]
    exact p.hide sm (by rw [m.root]; exact off)
  intro _ _ _ _ _ _ _ eq c _ py ih
  exact can_below ih fun p _ => push eq c p py

theorem can_raise (e : Raises s t) (f : Realizes U A k s g) : Can U A k t g := by
  induction e generalizing g with
  | tip le =>
    refine can_carry f ?_ (by intros; contradiction)
    intro z c
    cases c with
    | tip m => exact can_self ⟨_,.tip _ _,.tip (choices_le le m)⟩
  | fork le _ _ il ir =>
    refine can_carry f ?_ ?_
    · intro z c
      cases c with
      | fork m l r => exact can_fork (choices_le le m) (il l) (ir r)
    intro _ _ _ _ _ _ _ eq c h p
    cases eq
    exact again (choices_le le c) h p
  | left le _ ih =>
    refine can_carry f ?_ ?_
    · intro z c
      cases c with
      | fork m l r => exact can_below (ih l) fun p _ => again (choices_le le m) p r
    intro _ _ _ _ _ _ _ eq c h p
    cases eq
    exact again (choices_le le c) h p
  | @right C i j _ _ _ le _ ih =>
    have can := ih f
    obtain ⟨_,e,r⟩ := f
    have ch : g.bag ∈ choices U A k C i := by cases e <;> exact r.root
    exact can_copy (choices_le le ch) can

def fit (U A : Area n) (k : ℕ) (g : GuideTree n) (s : Target n) :=
  adjust U A k (forks g + volume s + 1) g s

theorem fit_lift (U A : Area n) (k : ℕ) (s : Target n) (link : g.Linked) :
    Lift g (fit U A k g s) := adjust_lift _ _ _ _ _ link

theorem fit_realizes (e : Raises s t) (p : Realizes U A k s g) (link : g.Linked) :
    Realizes U A k t (fit U A k g t) :=
  can_raise e p _ le_rfl link

theorem expansion_raises (e : Expansion s t) : Raises s t := by
  induction e with
  | tip => exact .tip le_rfl
  | fork _ _ l r => exact .fork le_rfl l r
  | more _ ih => exact .right le_rfl ih

theorem request (e : Expansion s t) (p : Realizes U A k s g) (link : g.Linked) (sub : g.names ⊆ U) :
    Feed U A k (some t) (fit U A k g t) := by
  have h := fit_lift U A k t link
  exact ⟨fit_realizes (expansion_raises e) p link,h.linked,h.names.le.trans sub⟩

end HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
