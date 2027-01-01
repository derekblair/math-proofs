import MathProofs.HasseJump.BagLeafSynchronize

/-! # Lifting a supplied witness to a requested expansion

Both the previous realization and the new projection can have extra
copies. Refine to one target retaining the actual loads, then duplicate
only bare bags in the supplied tree. A fresh search for a different
tree with the same root bag would lose the containment conclusion.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior
open Finset Guide

variable {n k : ℕ} {U L A : Area n} {s t a : Target n} {g h : GuideTree n}

/-- Two expansions of one input share a refinement. Each original fork
is counted just once even when both expansions repeat it. -/
theorem interleave {s a b : Target n} (l : Expansion s a) (r : Expansion s b) :
    ∃ u, Expansion a u ∧ Expansion b u ∧ volume u + volume s ≤ volume a + volume b := by
  let fuel := volume a + volume b
  have room : volume a + volume b ≤ fuel := le_rfl
  clear_value fuel
  induction fuel generalizing s a b with
  | zero =>
    cases l with
    | tip => cases r; exact ⟨_,.tip _ _,.tip _ _,le_rfl⟩
    | fork | more => simp only [volume] at room; omega
  | succ fuel ih =>
    cases l with
    | tip => cases r; exact ⟨_,.tip _ _,.tip _ _,le_rfl⟩
    | fork la lb =>
      cases r with
      | fork ra rb =>
        obtain ⟨_,x,y,h⟩ := ih la ra (by simp only [volume] at room ⊢; omega)
        obtain ⟨_,z,w,j⟩ := ih lb rb (by simp only [volume] at room ⊢; omega)
        exact ⟨_,.fork x z,.fork y w,by simp only [volume]; omega⟩
      | more rr =>
        obtain ⟨_,x,y,h⟩ := ih (.fork la lb) rr (by simp only [volume] at room ⊢; omega)
        exact ⟨_,.more x,.fork y (.tip _ _),by simp only [volume] at h ⊢; omega⟩
    | more ll =>
      obtain ⟨_,x,y,h⟩ := ih ll r (by simp only [volume] at room ⊢; omega)
      cases r <;> exact ⟨_,.fork x (.tip _ _),.more y,by simp only [volume] at h ⊢; omega⟩

theorem lift_supply (e : Expansion s a) (f : Realizes L A k s g) (link : g.Linked) :
    ∃ z, Realizes L A k a z ∧ Lift g z ∧ forks z + volume s ≤ forks g + volume a := by
  obtain ⟨_,d,p⟩ := f
  obtain ⟨_,x,y,h⟩ := interleave d e
  obtain ⟨z,q,w,eq⟩ := lift_fixed x p link
  exact ⟨z,⟨_,y,q⟩,w,by omega⟩

theorem synchronize_supply (e : Expansion s a) (m : Mate k a t)
    (f : Realizes L A k s g) (p : Realizes U A k t h)
    (left : g.Linked) (right : h.Linked) (share : g.names ∩ h.names ⊆ A) :
    ∃ z : GuideTree n, z.bag = g.bag ∪ h.bag ∧ z.names = g.names ∪ h.names ∧
      z.Linked ∧ Small k z ∧ Keeps g z ∧ Keeps h z ∧
      forks z + volume s ≤ forks g + forks h := by
  obtain ⟨_,q,l,bound⟩ := lift_supply e f left
  obtain ⟨z,root,names,link,small,i,j,cap⟩ := m.synchronize q p l.linked right
    (by rw [l.names]; exact share)
  exact ⟨z,by rw [root,l.root],by rw [names,l.names],link,small,l.keeps.trans i,j,by omega⟩

end HasseJump.Frontier.Detour.Leaf.Port.Interior
