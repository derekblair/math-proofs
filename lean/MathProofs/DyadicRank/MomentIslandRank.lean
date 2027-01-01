import MathProofs.DyadicRank.MomentIsland
import MathProofs.DyadicRank.FromLists

/-! A part selects rows by a diagonal matrix. On the side of
colour true the rank certificate can start in the right child.
All sibling blocks outside that child vanish. -/
noncomputable section
namespace DyadicRank.MomentIsland
open Finset Matrix
open Route (Input)
open Sparse (host)
variable {n r d : ℕ} {N : Input n} {f : Fin n → Bool} {vs : List (Fin n)}

theorem rank_part (N : Input n) (f : Fin n → Bool) (b : Bool) (s t : Finset (Fin n)) :
    (cut (host (part N f b)) s t).rank ≤ (cut (host N) s t).rank := by
  have he : cut (host (part N f b)) s t =
      mask (univ.filter fun x => f x = b) * cut (host N) s t := by
    ext x y
    by_cases hx : f x = b <;>
      simp [cut,mask,host,Matrix.mul_diagonal,Matrix.diagonal_mul,mem_part,hx]
  rw [he]
  exact rank_mul_le_right _ _

theorem bounded_part (f : Fin n → Bool) (b : Bool) (h : bounded (host N) r d vs) :
    bounded (host (part N f b)) r d vs := by
  induction d generalizing vs with
  | zero => trivial
  | succ d ih =>
    intro hv
    obtain ⟨ha,hb,hl,hr⟩ := h hv
    exact ⟨(rank_part _ _ _ _ _).trans ha,(rank_part _ _ _ _ _).trans hb,ih hl,ih hr⟩

theorem blank_rank {s t : List (Fin n)} (h : ∀ x ∈ s, ∀ y ∈ t, y ∉ N x) :
    (cut (host N) s.toFinset t.toFinset).rank ≤ r := by
  rw [rank_cut]
  have he : (host N).submatrix (fun x : s.toFinset => x.val)
      (fun y : t.toFinset => y.val) = 0 := by
    ext x y
    simp [host,h x.val (List.mem_toFinset.mp x.property) y.val (List.mem_toFinset.mp y.property)]
  rw [he,rank_zero]
  exact Nat.zero_le _

theorem bounded_blank (h : ∀ x ∈ vs, ∀ y, y ∉ N x) : bounded (host N) r d vs := by
  induction d generalizing vs with
  | zero => trivial
  | succ d ih =>
    have hl : ∀ x ∈ left vs, ∀ y, y ∉ N x :=
      fun x hx => h x (by rw [← join vs]; exact List.mem_append.mpr (Or.inl hx))
    have hr : ∀ x ∈ right vs, ∀ y, y ∉ N x :=
      fun x hx => h x (by rw [← join vs]; exact List.mem_append.mpr (Or.inr hx))
    exact fun _ => ⟨blank_rank (fun x hx y _ => hl x hx y),
      blank_rank (fun x hx y _ => hr x hx y),ih hl,ih hr⟩

theorem bounded_right (hc : Closed N f) (hl : ∀ x ∈ left vs, f x = false)
    (hr : bounded (host N) r d (right vs)) :
    bounded (host (part N f true)) r (d+1) vs := by
  have hz : ∀ x ∈ left vs, ∀ y, y ∉ part N f true x := by
    intro x hx y
    simp [mem_part,hl x hx]
  refine fun _ => ⟨blank_rank (fun x hx y _ => hz x hx y),blank_rank ?_,
    bounded_blank hz,bounded_part f true hr⟩
  intro x _ y hy hm
  obtain ⟨he,ht⟩ := (mem_part N f true x y).mp hm
  exact Bool.false_ne_true ((hl y hy).symm.trans ((hc x y he).symm.trans ht))

end DyadicRank.MomentIsland
