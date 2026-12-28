import MathProofs.Erdos151.RamseySix41Frame

/-! Suppose a silent double has a single contact from each blank
in each of its groups. In a matching, if two blanks share a contact
in the first group, replacing one by its mate gives two blanks
sharing a contact in the second group. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixBlanks.PairCut
open Frozen

structure Quiet (A : SimpleGraph Point) (L : Point → Label) (a b : Fin 6) (d : Point) :
    Prop extends Data A L a b d where
  no : Silent A L d
  ones : ∀ r ∈ blank L, hits A L r a = 1 ∧ hits A L r b = 1
  mass6 : mass A (blank L) = 6

variable {A : SimpleGraph Point} {L : Point → Label} {a b : Fin 6}
  {x f y l u v d s t : Point}

theorem Quiet.switch (h : Quiet A L a b d) : Quiet A L b a d :=
  ⟨h.toData.swap,h.no,fun z m => ⟨(h.ones z m).2,(h.ones z m).1⟩,h.mass6⟩

theorem Quiet.flipFirst (h : Quiet A L a b d) (r : Frame A L x f y l u v) :
    Frame A L f x y l u v := by
  refine ⟨r.eq.trans (by rw [insert_comm x f]),r.xf.symm,r.yl,r.uv,?_⟩
  intro z i
  apply all_leaves h.toSixBudget h.mass6
  rw [r.eq]
  simp only [mem_insert,mem_singleton] at i ⊢
  tauto

theorem Quiet.exchange (h : Quiet A L a b d) (r : Frame A L x f y l u v) :
    Frame A L u v y l f x := by
  refine ⟨r.eq.trans (by ext; simp only [mem_insert,mem_singleton]; tauto),
    r.uv,r.yl,r.xf.symm,?_⟩
  intro z i
  apply all_leaves h.toSixBudget h.mass6
  rw [r.eq]
  simp only [mem_insert,mem_singleton] at i ⊢
  tauto

theorem Quiet.contact (h : Quiet A L a b d) (m : x ∈ blank L) :
    ∃ s ∈ group L a, A.Adj x s := by
  obtain ⟨s,i⟩ := card_pos.mp (show 0 < (neighborsIn A (group L a) x).card from (h.ones x m).1.ge)
  exact ⟨s,(mem_neighbors.mp i).1,(mem_neighbors.mp i).2⟩

theorem Quiet.avoid (h : Quiet A L a b d) (w : Three A L x y u) :
    ∀ z ∈ ({x,y,u} : Finset Point), ¬ A.Adj d z :=
  fun z m e => (not_nonempty_iff_eq_empty.mpr (card_eq_zero.mp h.no))
    ⟨z,mem_neighbors.mpr ⟨w.sub m,e⟩⟩

theorem Quiet.exclude (h : Quiet A L a b d) (w : Three A L x y u)
    (i : s ∈ group L a) (e : A.Adj x s) (g : A.Adj u s) : ¬ A.Adj y s := by
  intro adj
  apply w.two h.toSixBudget i
  intro z m p j
  have edge : A.Adj z s := by
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl <;> assumption
  exact mem_singleton.mpr (card_le_one_iff.mp (h.ones z (w.sub m)).1.le j
    (mem_neighbors.mpr ⟨i,edge⟩))

theorem Quiet.force (h : Quiet A L a b d) (r : Frame A L x f y l u v)
    (i : s ∈ group L a) (e : A.Adj f s) (g : A.Adj u s) :
    ∃ t ∈ group L b, A.Adj f t ∧ A.Adj v t := by
  obtain ⟨t,j,k⟩ := h.switch.contact (x := f) (by rw [r.eq]; simp)
  refine ⟨t,j,k,?_⟩
  by_contra nv
  have forced {z : Point} (c : z = y ∨ z = l) : A.Adj z t := by
    have miss := h.exclude (r.cross h.toSixBudget c) i e g
    have w := (h.flipFirst r).turn.cross h.toSixBudget c
    rcases h.toData.meet w (h.avoid w) i j e k with b|b|b|b|b|b
    · exact (h.thin.tf (mem_univ _) (mem_univ _) (mem_univ _) r.xf b e).elim
    · exact (miss b).elim
    · exact (h.thin.tf (mem_univ _) (mem_univ _) (mem_univ _) r.uv g b).elim
    · exact (h.thin.tf (mem_univ _) (mem_univ _) (mem_univ _) r.xf b k).elim
    · exact b
    exact (nv b).elim
  exact h.thin.tf (mem_univ _) (mem_univ _) (mem_univ _) r.yl
    (forced (.inl rfl)) (forced (.inr rfl))

end Erdos151.MarkSums.SixBlanks.PairCut
