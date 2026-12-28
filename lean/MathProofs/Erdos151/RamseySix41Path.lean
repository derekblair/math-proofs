import MathProofs.Erdos151.RamseySix41Live

/-! Suppose a small group supplies two shared neighbors, one
for each end of the separate edge and opposite path leaves.
Both path centers would need its remaining vertex. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixBlanks.PairCut
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {a b : Fin 6}
  {x y z u v w d f l : Point}

theorem Shared.both (s : Shared A L a f u) (h : Priced A L)
    (r : Frame A L x f y l u v) (e : A.Adj x y) (t : Shared A L a l v) : False := by
  obtain ⟨p,i,fp,up⟩ := s.touch
  obtain ⟨q,j,lq,vq⟩ := t.touch
  have ne : p ≠ q := by
    intro same
    rw [same] at up
    exact h.thin.tf (mem_univ _) (mem_univ _) (mem_univ _) r.uv up vq
  let P := group L a \ {p,q}
  have one : P.card = 1 := by
    unfold P
    rw [card_sdiff_of_subset (pair_inside i j),card_pair_eq_two_iff.mpr ne,s.small]
  obtain ⟨w,m⟩ := card_pos.mp (show 0 < (neighborsIn A (group L a) y).card from s.force h r)
  obtain ⟨z,n⟩ := card_pos.mp (show 0 < (neighborsIn A (group L a) x).card from t.force h r.reverse.turn)
  obtain ⟨mw,yw⟩ := mem_neighbors.mp m
  obtain ⟨nz,xz⟩ := mem_neighbors.mp n
  have sw : w ∈ P := by
    refine mem_sdiff.mpr ⟨mw,?_⟩
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact (h.other s.small (r.cross h.toSixBudget (.inl rfl)) i fp up).2 yw
    exact h.thin.tf (mem_univ _) (mem_univ _) (mem_univ _) r.yl yw lq
  have sz : z ∈ P := by
    refine mem_sdiff.mpr ⟨nz,?_⟩
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact h.thin.tf (mem_univ _) (mem_univ _) (mem_univ _) r.xf xz fp
    exact (h.other t.small (r.reverse.turn.cross h.toSixBudget (.inl rfl)) j lq vq).2 xz
  rw [card_le_one_iff.mp one.le sz sw] at xz
  exact h.thin.tf (mem_univ _) (mem_univ _) (mem_univ _) e xz yw

theorem Data.no_edge (p : Data A L a b d) (no : Silent A L d) (m : z ∈ blank L) :
    ¬ A.Adj d z := fun edge => (not_nonempty_iff_eq_empty.mpr (card_eq_zero.mp no))
      ⟨z,mem_neighbors.mpr ⟨m,edge⟩⟩

theorem Data.quiet_share (p : Data A L a b d) (h : Priced A L)
    (r : Frame A L x f y l u v) (e : A.Adj x y) (no : Silent A L d)
    (s : Shared A L a f u) : False := by
  obtain ⟨w,i,fw,uw⟩ := s.touch
  have gb := (p.miss p.diff p.lab no).2.1
  have initial := h.leaf_hit (z := f) (by rw [r.eq]; simp) (r.leaf f (by simp)) gb
  obtain ⟨z,m⟩ := card_pos.mp (show 0 < (neighborsIn A (group L b) f).card from initial.ge)
  obtain ⟨j,fz⟩ := mem_neighbors.mp m
  have vz : ¬ A.Adj v z := by
    intro edge
    have t : Shared A L b f v := ⟨gb,z,j,fz,edge⟩
    have := s.force h r
    have := t.force h r.turn
    have := h.one_pair (z := y) (by rw [r.eq]; simp) (r.reverse.pair h e.symm)
      p.diff s.small gb
    omega
  have lz : A.Adj l z := by
    have T := r.reverse.turn.cross h.toSixBudget (.inl rfl)
    rcases p.meet T (fun _ k => p.no_edge no (T.sub k)) i j fw fz with g|g|g|g|g|g
    · exact ((h.other s.small (r.triple h.toSixBudget) i fw uw).2 g).elim
    · exact (p.thin.tf (mem_univ _) (mem_univ _) (mem_univ _) r.xf g fw).elim
    · exact (p.thin.tf (mem_univ _) (mem_univ _) (mem_univ _) r.uv uw g).elim
    · exact g
    · exact (p.thin.tf (mem_univ _) (mem_univ _) (mem_univ _) r.xf g fz).elim
    exact (vz g).elim
  have T := r.triple p.toSixBudget
  rcases p.crossing h r.turn e (fun _ k => p.no_edge no (T.sub k)) with t|t|t|t
  · exact s.unique h r t
  · exact s.both h r e t
  · obtain ⟨q,k,qf,qv⟩ := t.touch
    rw [card_le_one_iff.mp initial.le (mem_neighbors.mpr ⟨k,qf⟩) m] at qv
    exact vz qv
  obtain ⟨q,k,ql,qv⟩ := t.touch
  have one := h.unit (a := b) (z := l) (by rw [r.eq]; simp) gb
  rw [card_le_one_iff.mp one (mem_neighbors.mpr ⟨k,ql⟩) (mem_neighbors.mpr ⟨j,lz⟩)] at qv
  exact vz qv

end Erdos151.MarkSums.SixBlanks.PairCut
