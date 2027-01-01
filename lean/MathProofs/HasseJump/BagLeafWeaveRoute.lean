import MathProofs.HasseJump.BagLeafWeaveFit

/-! # Executable consumption of an input block -/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
open Finset Guide

variable {n k : ℕ} {L A B : Area n} {p q s a b : Slot n} {g : GuideTree n}

def splitAt (a b : Slot n) : GuideTree n → GuideTree n × GuideTree n
  | .tip _ => (.tip ∅,.tip ∅)
  | .fork _ l r => if a.isSome || !b.isSome then (l,r) else (r,l)

theorem core_split {i : ℕ} (f : Core L A k (expandAt B i a b) g) (ok : g.Linked)
    (sub : g.names ⊆ L) : Divide L A k a b g (splitAt a b g).1 (splitAt a b g).2 := by
  cases a <;> cases b <;> simp only [expandAt] at f
  · cases f; exact split_tip sub
  · cases f with
    | fork _ x y => exact (split_fork (a := some _) (b := none) x y ok sub).swap
  · cases f with
    | fork _ x y => exact split_fork x y ok sub
  cases f with
  | fork _ x y => exact split_fork x y ok sub

def peelable (L A : Area n) (k : ℕ) (u : Slot n) : GuideTree n → Bool
  | .tip _ => false
  | .fork D x y => detect L A k x (body u) && decide (y.names ∩ A ⊆ D)

theorem last_copy (f : Feed L A k (consume s a b) g)
    (ok : follows s p q = true) (hl : Reads p a) (hr : Reads q b)
    (last : ¬ peelable L A k (consume s a b) g = true) :
    Divide L A k a b g (splitAt a b g).1 (splitAt a b g).2 := by
  let u := consume s a b
  have core : Core L A k (body u) g := by
    refine peel (P := fun z => (¬ peelable L A k u z = true) → Core L A k (body u) z)
      f.1 (fun h _ => h) ?_ ?_ last
    · intro x y h _ off _ no
      exact (no (by rw [peelable,Bool.and_eq_true,decide_eq_true_eq]
                    exact ⟨detect_complete h,off⟩)).elim
    intro _ _ _ _ D x y _ _ h z _ no
    apply False.elim
    apply no
    rw [peelable,Bool.and_eq_true,decide_eq_true_eq,boundary z,Target.boundary]
    exact ⟨detect_complete h,empty_subset _⟩
  unfold u at core
  cases s with
  | none =>
    have eq : p = none ∧ q = none := by cases p <;> cases q <;> simp [follows] at ok ⊢
    obtain ⟨rfl,rfl⟩ := eq
    cases hl
    cases hr
    change Core L A k (.tip ∅ 0) g at core
    cases core
    exact split_tip f.2.2
  | some t => exact core_split (B := t.mask) (i := load (some t)) core f.2.1 f.2.2

/-- Every step peels off exactly one existing side tree. A zero
load padding tree may itself have hidden branches. -/
def foldFeed {P : GuideTree n → Type} (ok : follows s p q = true) (hl : Reads p a) (hr : Reads q b)
    (base : ∀ {x y z}, Feed L A k (consume s a b) x → Divide L A k a b x y z → P x)
    (step : ∀ {x y D}, Feed L A k (consume s a b) (.fork D x y) →
      Feed L A k (consume s a b) x → Small k y → y.names ∩ A ⊆ D → P x → P (.fork D x y)) :
    (g : GuideTree n) → Feed L A k (consume s a b) g → P g
  | .tip _, f => base f (last_copy f ok hl hr (by simp [peelable]))
  | .fork D x y, f =>
    if h : peelable L A k (consume s a b) (.fork D x y) = true then
      have test : detect L A k x (body (consume s a b)) = true ∧ y.names ∩ A ⊆ D := by
        rwa [peelable,Bool.and_eq_true,decide_eq_true_eq] at h
      have m : Feed L A k (consume s a b) x :=
        ⟨detect_sound test.1,f.2.1.1,first_sub.trans f.2.2⟩
      step f m (small_fork.mp (small f.1)).2.2 test.2
        (foldFeed ok hl hr base step x m)
    else base f (last_copy f ok hl hr h)

end HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
