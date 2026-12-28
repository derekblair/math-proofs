import MathProofs.Erdos151.RamseySix41Cross

/-! A double meeting the path at x misses every other blank.
To pay for the separate edge, both of its marks would have
to occur in private contacts at the other center. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixBlanks.PairCut
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {a b : Fin 6}
  {x y z u v w d f l : Point}

theorem Frame.pair (r : Frame A L x f y l u v) (h : Priced A L)
    (e : A.Adj x y) : deg A L x = 2 := by
  have mx : x ∈ blank L := by rw [r.eq]; simp
  have two := one_lt_card.mpr (show ∃ a ∈ neighborsIn A (blank L) x,
      ∃ b ∈ neighborsIn A (blank L) x, a ≠ b from
    ⟨f,mem_neighbors.mpr ⟨by rw [r.eq]; simp,r.xf⟩,y,
      mem_neighbors.mpr ⟨by rw [r.eq]; simp,e⟩,(r.diff h.toSixBudget).2.2.2.2.2.1⟩)
  change 1 < deg A L x at two
  have := h.range x mx
  omega

theorem Data.live_share (p : Data A L a b d) (h : Priced A L)
    (r : Frame A L x f y l u v) (e : A.Adj x y) (dx : A.Adj d x) :
    Shared A L a f u ∨ Shared A L b f u := by
  have mx : x ∈ blank L := by rw [r.eq]; simp
  have no (z) (i : z ∈ ({f,l,v} : Finset Point)) : ¬ A.Adj d z := by
    apply p.only mx dx z
    refine mem_erase.mpr ⟨?_,(r.turn.triple p.toSixBudget).sub i⟩
    obtain ⟨xf,_,xl,_,xv,_⟩ := r.diff p.toSixBudget
    simp only [mem_insert,mem_singleton] at i
    rcases i with rfl|rfl|rfl
    · exact xf.symm
    · exact xl.symm
    exact xv.symm
  rcases p.crossing h r e no with s|s|s|s
  · exact .inl s
  · have := s.force h r.reverse
    have := p.live_miss h mx dx s.small
    omega
  · exact .inr s
  have := s.force h r.reverse
  have := p.swap.live_miss h mx dx s.small
  omega

theorem Data.live (p : Data A L a b d) (h : Priced A L)
    (r : Frame A L x f y l u v) (e : A.Adj x y) (dx : A.Adj d x) : False := by
  have impossible {c k : Fin 6} (ne : c ≠ k)
      (s : Shared A L c f u) (t : Shared A L k f v) : False := by
    have := s.force h r
    have := t.force h r.turn
    have := h.one_pair (z := y) (by rw [r.eq]; simp) (r.reverse.pair h e.symm) ne s.small t.small
    omega
  rcases p.live_share h r e dx with s|s <;> rcases p.live_share h r.turn e dx with t|t
  · exact s.unique h r t
  · exact impossible p.diff s t
  · exact impossible p.diff.symm s t
  exact s.unique h r t

end Erdos151.MarkSums.SixBlanks.PairCut
