import MathProofs.HasseJump.BagLeafWeaveDetect

/-! # Fitting a fixed tree to another target by copying bare roots -/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
open Finset Guide

variable {n k i d : ℕ} {U A B C : Area n} {s t : Target n} {g l r z : GuideTree n}

abbrev Adjust (n : ℕ) := GuideTree n → Target n → GuideTree n

def above (f : Adjust n) (g : GuideTree n) : Target n → List (GuideTree n)
  | .tip _ _ => []
  | .fork _ _ a _ => [.fork g.bag (f g a) (.tip ∅)]

def splitTrial (f : Adjust n) (B : Area n) (x y : GuideTree n) : Target n → List (GuideTree n)
  | .tip _ _ => []
  | .fork _ _ a b => [.fork B (f x a) (f y b)]

def below (f : Adjust n) : GuideTree n → Target n → List (GuideTree n)
  | .tip _, _ => []
  | .fork B x y, u => .fork B (f x u) y :: splitTrial f B x y u

def trials (f : Adjust n) (g : GuideTree n) (s : Target n) :=
  g :: (below f g s ++ above f g s)

def adjust (U A : Area n) (k : ℕ) : ℕ → Adjust n
  | 0, g, _ => g
  | d+1, g, s =>
    ((trials (adjust U A k d) g s).find? fun z => detect U A k z s).getD g

theorem trials_lift {f : Adjust n} (ok : ∀ x u, x.Linked → Lift x (f x u))
    (link : g.Linked) (m : z ∈ trials f g s) : Lift g z := by
  rw [trials,List.mem_cons,List.mem_append] at m
  rcases m with rfl | m | m
  · exact ⟨rfl,rfl,link,.refl _⟩
  · cases g with
    | tip => cases m
    | fork B x y =>
      rw [below,List.mem_cons] at m
      rcases m with rfl|m
      · exact .fork link (ok x s link.1) ⟨rfl,rfl,link.2.1,.refl _⟩
      cases s with
      | tip => cases m
      | fork C i a b =>
        obtain rfl := List.mem_singleton.mp m
        exact .fork link (ok x a link.1) (ok y b link.2.1)
  cases s with
  | tip => cases m
  | fork C i a b =>
    obtain rfl := List.mem_singleton.mp m
    have h := ok g a link
    rw [← h.root]
    exact h.more

theorem adjust_lift (U A : Area n) (k d : ℕ) (s : Target n) (link : g.Linked) :
    Lift g (adjust U A k d g s) := by
  induction d generalizing s g with
  | zero => exact ⟨rfl,rfl,link,.refl _⟩
  | succ d ih =>
    rw [adjust]
    cases e : (trials (adjust U A k d) g s).find? (fun z => detect U A k z s) with
    | none => exact ⟨rfl,rfl,link,.refl _⟩
    | some z => exact trials_lift (fun _ u => ih u) link (List.mem_of_find?_eq_some e)

theorem win (m : z ∈ trials (adjust U A k d) g s) (p : Realizes U A k s z) :
    Realizes U A k s (adjust U A k (d+1) g s) := by
  rw [adjust]
  cases e : (trials (adjust U A k d) g s).find? (fun z => detect U A k z s) with
  | none =>
    have no := List.find?_eq_none.mp e z m
    simp [detect_complete p] at no
  | some z =>
    have h := List.find?_some e
    exact detect_sound (g := z) h

def Can (U A : Area n) (k : ℕ) (s : Target n) (g : GuideTree n) :=
  ∀ d, forks g + volume s ≤ d → g.Linked → Realizes U A k s (adjust U A k (d+1) g s)

theorem can_self (p : Realizes U A k s g) : Can U A k s g :=
  fun _ _ _ => win (List.mem_cons_self) p

theorem can_below (il : Can U A k s l)
    (push : ∀ {z}, Realizes U A k s z → Lift l z → Realizes U A k s (.fork B z r)) :
    Can U A k s (.fork B l r) := by
  intro d room link
  cases d with
  | zero => simp only [forks] at room; omega
  | succ d =>
    have h := il d (by simp only [forks] at room; omega) link.1
    refine win ?_ (push h (adjust_lift U A k (d+1) s link.1))
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (by rw [below]; exact List.mem_cons_self))

theorem can_fork (m : B ∈ choices U A k C i) (il : Can U A k s l) (ir : Can U A k t r) :
    Can U A k (.fork C i s t) (.fork B l r) := by
  intro d room link
  cases d with
  | zero => simp only [forks] at room; omega
  | succ d =>
    have a := il d (by simp only [forks,volume] at room; omega) link.1
    have b := ir d (by simp only [forks,volume] at room; omega) link.2.1
    refine win ?_ (pair m a b)
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (by rw [below,splitTrial]; exact List.mem_cons_of_mem _ List.mem_cons_self))

theorem can_copy (m : g.bag ∈ choices U A k C i) (p : Can U A k s g) :
    Can U A k (.fork C i s (.tip ∅ 0)) g := by
  intro d room link
  cases d with
  | zero => simp only [volume] at room; omega
  | succ d =>
    have a := p d (by simp only [volume] at room; omega) link
    rw [← (adjust_lift U A k (d+1) s link).root] at m
    refine win ?_ (pair m a pad)
    apply List.mem_cons_of_mem
    apply List.mem_append_right
    rw [above,(adjust_lift U A k (d+1) s link).root]
    exact List.mem_cons_self

end HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
