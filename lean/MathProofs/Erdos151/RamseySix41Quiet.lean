import MathProofs.Erdos151.RamseySix41QuietStep

/-! Two applications of the contact rule use two colors of the
first group on the same two matching edges. The remaining edge
needs two new colors, but the group has only three vertices. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixBlanks.PairCut
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {a b : Fin 6}
  {x f y l u v d s : Point}

theorem Quiet.no_pair (h : Quiet A L a b d) (r : Frame A L x f y l u v)
    (i : s ∈ group L a) (e : A.Adj f s) (g : A.Adj u s) : False := by
  obtain ⟨t,j,ft,vt⟩ := h.force r i e g
  obtain ⟨w,k,vw,xw⟩ := h.switch.force (h.exchange r) j vt ft
  have ne : s ≠ w := by
    intro eq
    rw [eq] at g
    exact h.thin.tf (mem_univ _) (mem_univ _) (mem_univ _) r.uv g vw
  let P := group L a \ {s,w}
  have one : P.card = 1 := by
    unfold P
    rw [card_sdiff_of_subset (pair_inside i k),card_pair_eq_two_iff.mpr ne,
      (h.miss h.diff h.lab h.no).1]
  have left {z : Point} (c : z = y ∨ z = l) : ∃ q ∈ P, A.Adj z q := by
    have m : z ∈ blank L := by rw [r.eq]; rcases c with rfl|rfl <;> simp
    obtain ⟨q,n,adj⟩ := h.contact m
    refine ⟨q,mem_sdiff.mpr ⟨n,?_⟩,adj⟩
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact h.exclude (r.cross h.toSixBudget c) i e g adj
    exact h.exclude ((h.flipFirst r).turn.cross h.toSixBudget c) k xw vw adj
  obtain ⟨q,m,eq⟩ := left (.inl rfl)
  obtain ⟨p,n,ep⟩ := left (.inr rfl)
  rw [card_le_one_iff.mp one.le n m] at ep
  exact h.thin.tf (mem_univ _) (mem_univ _) (mem_univ _) r.yl eq ep

theorem Data.all_unit (p : Data A L a b d) (no : Silent A L d)
    (ones : ∀ z ∈ blank L, hits A L z a = 1 ∧ hits A L z b = 1)
    (six : mass A (blank L) = 6) (r : Frame A L x f y l u v) : False := by
  have h : Quiet A L a b d := ⟨p,no,ones,six⟩
  have m : u ∈ blank L := by rw [r.eq]; simp
  obtain ⟨s,i,e⟩ := h.contact m
  obtain ⟨t,j,g⟩ := h.switch.contact m
  have w := r.turn.triple p.toSixBudget
  rcases p.meet w (h.avoid w) i j e g with c|c|c|c|c|c
  · exact h.no_pair r i c e
  · exact h.no_pair r.reverse i c e
  · exact p.thin.tf (mem_univ _) (mem_univ _) (mem_univ _) r.uv e c
  · exact h.switch.no_pair r j c g
  · exact h.switch.no_pair r.reverse j c g
  exact p.thin.tf (mem_univ _) (mem_univ _) (mem_univ _) r.uv g c

end Erdos151.MarkSums.SixBlanks.PairCut
