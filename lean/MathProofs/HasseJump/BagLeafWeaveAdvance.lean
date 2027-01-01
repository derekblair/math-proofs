import MathProofs.HasseJump.BagLeafWeaveProfile

/-! # One advance or one extra copy of an input comparison -/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
open Finset Guide

variable {n : ℕ} {s t : Target n} {p q x y : Slot n} {C : Area n} {i : ℕ}

def live : Target n → Bool
  | .tip _ _ => false
  | .fork _ _ _ _ => true

def weight : Slot n → ℕ
  | none => 0
  | some z => volume z

/-- At an inactive slot there may be no further retained edge. -/
inductive Matches : Slot n → Target n → Prop where
  | off {C : Area n} {i : ℕ} : Matches none (.tip C i)
  | on {s t : Target n} : Raises s t → Matches (some s) t

theorem Matches.top (h : Matches p t) :
    (∀ z ∈ p.toList, z.mask = t.mask) ∧ load p ≤ load (some t) := by
  cases h with
  | off => exact ⟨by simp,Nat.zero_le _⟩
  | on e =>
    cases e <;> exact ⟨by simp [Target.mask],by simp only [load]; assumption⟩

def Copies (p : Slot n) (t : Target n) (q : Slot n) :=
  Matches q t ∧ q.isSome = live t ∧ follows p q none = true

theorem Matches.wait (h : Matches p t) : ∃ q, Copies p t q ∧ weight q ≤ weight p := by
  cases h with
  | off => exact ⟨none,⟨.off,rfl,rfl⟩,le_rfl⟩
  | @on s t e =>
    cases s with
    | tip => cases e; exact ⟨none,⟨.off,rfl,rfl⟩,le_rfl⟩
    | fork =>
      refine ⟨_,⟨.on e,?_,?_⟩,le_rfl⟩
      · cases e <;> rfl
      exact decide_eq_true (.inl rfl)

def Extra (p : Slot n) (t : Target n) :=
  ∃ q, Copies p t q ∧ weight q < weight p ∧ live t = true

def Next (p x y : Slot n) :=
  ∃ a b, BelowSlot a x ∧ BelowSlot b y ∧ follows p a b = true

theorem advance_one {a : Target n} (h : Matches p (.fork C i a (.tip ∅ 0))) :
    Extra p (.fork C i a (.tip ∅ 0)) ∨ Next p (some a) none := by
  cases h with
  | on e =>
    cases e with
    | fork _ l r =>
      cases to_pad r
      exact .inr ⟨_,_,.on l,.off,decide_eq_true (.inr ⟨rfl,rfl⟩)⟩
    | left _ l =>
      exact .inl ⟨_,⟨.on l,rfl,decide_eq_true (.inr ⟨rfl,rfl⟩)⟩,
        by simp [weight,volume],rfl⟩
    | right _ l => exact .inr ⟨_,_,.on l,.off,decide_eq_true (.inl rfl)⟩

theorem advance (h : Matches p (expandAt C i x y)) (ok : GoodTail y) :
    Extra p (expandAt C i x y) ∨ Next p x y := by
  cases x <;> cases y
  · rw [expandAt] at h
    cases h with
    | off => exact .inr ⟨_,_,.off,.off,rfl⟩
    | on e => cases e; exact .inr ⟨_,_,.off,.off,rfl⟩
  · rcases advance_one h with a | ⟨u,v,l,r,m⟩
    · exact .inl a
    cases r
    cases l
    refine .inr ⟨_,_,.off,.on (by assumption),?_⟩
    cases p with
    | none => cases m
    | some z => cases z <;> exact m
  · exact advance_one h
  rw [expandAt] at h ⊢
  cases h with
  | on e =>
    cases e with
    | fork _ l r => exact .inr ⟨_,_,.on l,.on r,decide_eq_true ⟨rfl,rfl⟩⟩
    | left _ l =>
      exact .inl ⟨_,⟨.on l,rfl,decide_eq_true (.inr ⟨rfl,rfl⟩)⟩,
        by simp [weight,volume],rfl⟩
    | right => exact ((ok _ rfl).2 0 rfl).elim

theorem live_profile (S : Area n) (f : Area n → ℕ) (g : GuideTree n) :
    live (profile S f g) = decide (¬ g.names ∩ S ⊆ g.bag) := by
  cases g with
  | tip B => simp [profile,live,GuideTree.names,GuideTree.bag]
  | fork B l r =>
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,profile,GuideTree.names,GuideTree.bag,union_inter_distrib_right,
      union_inter_distrib_right,union_subset_iff,union_subset_iff]
    by_cases a : l.names ∩ S ⊆ B <;> by_cases b : r.names ∩ S ⊆ B <;>
      simp [pruneAt,a,b,expandAt,live,inter_subset_left]

end HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
