import MathProofs.HasseJump.BagLeafWeaveTwig

/-! # One legal play below two incoming limits and an outgoing allowance -/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
open Finset Guide

variable {n i j k : ℕ} {c : Config n} {B F L R : Area n} {x y : Cell n}
  {p q a b d e u v : Slot n} {s t : Target n}

/-- Allowances at one bag. Both incoming charges may decrease independently. -/
def Room (c : Config n) (B : Area n) (i j k : ℕ) :=
  ∀ p q, load p ≤ i → load q ≤ j →
    B.card + load p + load q ≤ c.cap ∧
    rounded (c.price (B ∩ c.outgoing)) c.cap B c.outgoing p q ≤ k

def FitsSlot (p : Slot n) (C : Area n) (i : ℕ) :=
  (∀ z ∈ p.toList, z.mask = C) ∧ load p ≤ i

theorem fits_slot (m : Matches p (expandAt B i u v)) : FitsSlot p B i := by
  have h := m.top
  cases u <;> cases v <;> exact h

theorem join_twigs (room : Room c B i j k) (sub : B ⊆ c.localBag)
    (names : F = B ∪ (L ∪ R)) (sep : L ∩ R ⊆ B)
    (fp : FitsSlot p (B ∩ c.first) i) (fq : FitsSlot q (B ∩ c.second) j)
    (l : Twig c B L x a d u) (r : Twig c B R y b e v)
    (one : follows p a b = true) (two : follows q d e = true)
    (ok : Padded t) (up : Raises (expandAt (B ∩ c.outgoing) k u v) t) :
    Achieves c B F p q t := by
  obtain ⟨fit,limit⟩ := room p q fp.2 fq.2
  let seed : Cell n := ⟨B,F,p,q,.tip ∅ 0⟩
  let z : Cell n := {seed with out := output c seed x y}
  have seen : F = B ∪ (x.seen ∪ y.seen) := by
    rw [names]
    refine Subset.antisymm (union_subset subset_union_left (union_subset ?_ ?_))
      (union_subset_union subset_rfl (union_subset_union l.small r.small))
    · exact l.retained.trans (union_subset_union subset_rfl subset_union_left)
    exact r.retained.trans (union_subset_union subset_rfl subset_union_right)
  have graph : graphOK c z x y :=
    ⟨sub,seen,l.allowed,r.allowed,(inter_subset_inter l.small r.small).trans sep⟩
  have pl : port B c.first Cell.fst z x y = true := by
    rw [port,decide_eq_true_eq,l.first,r.first]
    exact ⟨l.liveL,r.liveL,fp.1,one⟩
  have pr : port B c.second Cell.snd z x y = true := by
    rw [port,decide_eq_true_eq,l.second,r.second]
    exact ⟨l.liveR,r.liveR,fq.1,two⟩
  have out : z.out = output c z x y := rfl
  refine ⟨z,play_pair l.present r.present graph fit pl pr out,rfl,rfl,rfl,rfl,?_⟩
  have bound := rounded_spec (S := c.outgoing) (c.price (B ∩ c.outgoing)) fit
  have h := send_spec (price := c.price) (C := B ∩ c.outgoing)
    (x := keep B c.outgoing x) (y := keep B c.outgoing y)
    (Nat.le_trans (Nat.le_add_right _ _) bound.2.2) bound.2.1
    (keep_ready (c := c) l.ready) (keep_ready (c := c) r.ready)
  exact compare_into h.2.2 (compare_into (expand_mono _ limit l.output r.output) up ok) ok

theorem extra_alignment {C : Area n} (t : Target n)
    (h : t = expandAt C i u v) :
    Raises (expandAt C i (if live t then some t else none) none) t := by
  subst t
  cases u <;> cases v
  · exact .refl _
  all_goals exact .left le_rfl (.refl _)

end HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
