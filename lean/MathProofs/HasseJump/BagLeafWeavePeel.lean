import MathProofs.HasseJump.BagLeafStretch
import MathProofs.HasseJump.BagLeafConsume

/-! # Induction on one block of a realization, including its attachments -/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
open Finset Guide

variable {n k i : ℕ} {U A B C : Area n} {s t : Target n} {g l r : GuideTree n}

theorem boundary (f : Realizes U A k s g) : g.names ∩ A = s.boundary := by
  obtain ⟨_,e,p⟩ := f
  obtain ⟨_,q,h⟩ := fixed_iff.mp p
  rw [h.boundary,q.regions.2,e.regions.2]

theorem small (f : Realizes U A k s g) : Small k g := by
  obtain ⟨_,_,p⟩ := f
  exact p.small

theorem pad : Realizes U A k (.tip ∅ 0) (.tip ∅) :=
  ⟨_,.tip _ _,.tip (by simp [choices])⟩

theorem pair (c : B ∈ choices U A k C i) (p : Realizes U A k s l) (q : Realizes U A k t r) :
    Realizes U A k (.fork C i s t) (.fork B l r) := by
  obtain ⟨_,a,f⟩ := p
  obtain ⟨_,b,h⟩ := q
  exact ⟨_,.fork a b,.fork c f h⟩

theorem again (c : B ∈ choices U A k C i) (p : Realizes U A k (.fork C i s t) l)
    (q : Realizes U A k (.tip ∅ 0) r) : Realizes U A k (.fork C i s t) (.fork B l r) := by
  obtain ⟨_,a,f⟩ := p
  obtain ⟨_,b,h⟩ := q
  cases b
  exact ⟨_,.more a,.fork c f h⟩

inductive Core (U A : Area n) (k : ℕ) : Target n → GuideTree n → Prop where
  | tip {B C : Area n} {i : ℕ} : B ∈ choices U A k C i → Core U A k (.tip C i) (.tip B)
  | fork {B C : Area n} {i : ℕ} {s t : Target n} {l r : GuideTree n} : B ∈ choices U A k C i →
      Realizes U A k s l → Realizes U A k t r → Core U A k (.fork C i s t) (.fork B l r)

theorem peel {P : GuideTree n → Prop} (p : Realizes U A k s g)
    (base : ∀ {z}, Core U A k s z → P z)
    (hide : ∀ {x y}, Realizes U A k s x → Small k y → y.names ∩ A ⊆ x.bag →
      P x → P (.fork x.bag x y))
    (more : ∀ {C i a b D x y}, s = .fork C i a b → D ∈ choices U A k C i →
      Realizes U A k s x → Realizes U A k (.tip ∅ 0) y → P x → P (.fork D x y)) :
    P g := by
  obtain ⟨u,e,f⟩ := p
  induction f with
  | tip m =>
    cases e
    exact base (.tip m)
  | fork c l r il _ =>
    cases e with
    | fork el er => exact base (.fork c ⟨_,el,l⟩ ⟨_,er,r⟩)
    | more d => exact more rfl c ⟨_,d,l⟩ ⟨_,.tip _ _,r⟩ (il d)
  | hide h sm off ih => exact hide ⟨_,e,h⟩ sm off (ih e)

def Transport (U A : Area n) (k : ℕ) (s : Target n) (g : GuideTree n) :=
  g.Linked → ∃ z, Realizes U A k s z ∧ Lift g z

theorem carry {s t : Target n} (f : Realizes U A k s g)
    (top : ∀ {z}, Core U A k s z → Transport U A k t z)
    (push : ∀ {C i a b D x y}, s = .fork C i a b → D ∈ choices U A k C i →
      Realizes U A k t x → Realizes U A k (.tip ∅ 0) y → Realizes U A k t (.fork D x y)) :
    Transport U A k t g := by
  refine peel (P := Transport U A k t) f top ?_ ?_
  · intro x y _ sm off ih link
    obtain ⟨z,h,p⟩ := ih link.1
    have q : y.names ∩ A ⊆ z.bag := by rw [p.root]; exact off
    refine ⟨_,h.hide sm q,?_⟩
    rw [p.root]
    exact .fork link p ⟨rfl,rfl,link.2.1,.refl _⟩
  intro C i a b D x y eq c _ py ih link
  obtain ⟨z,h,p⟩ := ih link.1
  exact ⟨_,push eq c h py,.fork link p ⟨rfl,rfl,link.2.1,.refl _⟩⟩

/-- Shortening the output may copy a bare bag. All old covering bags survive. -/
theorem transport (e : Raises s t) (f : Realizes U A k s g) : Transport U A k t g := by
  induction e generalizing g with
  | tip le =>
    refine carry f ?_ (by intros; contradiction)
    intro z c link
    cases c with
    | tip m => exact ⟨_,⟨_,.tip _ _,.tip (choices_le le m)⟩,rfl,rfl,link,.refl _⟩
  | fork le _ _ il ir =>
    refine carry f ?_ ?_
    · intro z c link
      cases c with
      | fork m l r =>
        obtain ⟨_,u,a⟩ := il l link.1
        obtain ⟨_,v,b⟩ := ir r link.2.1
        exact ⟨_,pair (choices_le le m) u v,.fork link a b⟩
    intro _ _ _ _ _ _ _ eq c h p
    cases eq
    exact again (choices_le le c) h p
  | left le _ ih =>
    refine carry f ?_ ?_
    · intro z c link
      cases c with
      | fork m l r =>
        obtain ⟨_,u,a⟩ := ih l link.1
        exact ⟨_,again (choices_le le m) u r,.fork link a ⟨rfl,rfl,link.2.1,.refl _⟩⟩
    intro _ _ _ _ _ _ _ eq c h p
    cases eq
    exact again (choices_le le c) h p
  | @right C i j _ _ _ le _ ih =>
    intro link
    obtain ⟨z,h,p⟩ := ih f link
    obtain ⟨_,e,r⟩ := f
    have ch : g.bag ∈ choices U A k C i := by cases e <;> exact r.root
    have c := choices_le le ch
    rw [← p.root] at c
    exact ⟨_,pair c h pad,p.more⟩

end HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
