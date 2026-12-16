import MathProofs.C10StrongClique.Counting

/-! Restrictions on edges that avoid all centers of a fan. -/

namespace C10Profile.Fan

open Finset
variable {V : Type} {G H : SimpleGraph V} {k : ℕ} (F : Fan G H k)

theorem meet (sub : H ≤ G) (strong : StrongEdges G H) {x y : V}
    (ox : F.Out x) (oy : F.Out y) (xy : H.Adj x y) (i : Fin k) :
    G.Adj x (F.c i) ∨ G.Adj x (F.l i) ∨ G.Adj y (F.c i) ∨ G.Adj y (F.l i) := by
  rcases strong xy (F.spoke i) with h|h|h|h|h|h|h|h
  · exact (ox i h).elim
  · exact .inl (h ▸ (sub (F.spoke i)).symm)
  · exact (oy i h).elim
  · exact .inr (.inr (.inl (h ▸ (sub (F.spoke i)).symm)))
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

theorem wide (sub : H ≤ G) (strong : StrongEdges G H) (free : Free G)
    (hk : 7 ≤ k) {x y : V} (ox : F.Out x) (oy : F.Out y) (xy : H.Adj x y) :
    F.Wide x ∨ F.Wide y := by
  classical
  by_contra! h
  let A (z : V) := univ.filter fun i => G.Adj z (F.c i)
  let B (z : V) := univ.filter fun i => G.Adj z (F.l i)
  have few (z : V) (oz : F.Out z) (w : ¬ F.Wide z) : (A z ∪ B z).card ≤ 2 := by
    have ha : (A z).card ≤ 1 := card_le_one.mpr fun i hi j hj =>
      Classical.byContradiction fun ne => w ⟨i,j,ne,(mem_filter.mp hi).2,(mem_filter.mp hj).2⟩
    have hb : (B z).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      by_contra ne
      exact ne (F.detour4 free hk (F.leaf_out i) oz (F.leaf_out j)
        (mem_filter.mp hi).2.symm (mem_filter.mp hj).2 (fun e => ne (F.l.injective e))
        (sub (F.spoke i)).symm (sub (F.spoke j)).symm)
    exact (card_union_le _ _).trans (Nat.add_le_add ha hb)
  have incl : (univ : Finset (Fin k)) ⊆ (A x ∪ B x) ∪ (A y ∪ B y) := by
    intro i _
    simp only [A,B,mem_union,mem_filter,mem_univ,true_and,or_assoc]
    exact F.meet sub strong ox oy xy i
  have hi := (card_le_card incl).trans ((card_union_le _ _).trans
    (Nat.add_le_add (few x ox h.1) (few y oy h.2)))
  rw [card_univ,Fintype.card_fin] at hi
  omega

/-- If y has no center contact and x has no leaf contact, every center
must meet x. A contact from y to a leaf would be a forbidden detour. -/
theorem force_full (sub : H ≤ G) (strong : StrongEdges G H) (free : Free G)
    (hk : 7 ≤ k) {x y : V} (ox : F.Out x) (oy : F.Out y) (xy : H.Adj x y)
    (wx : F.Wide x) (ny : ¬ F.Touch y) (nl : ∀ i, ¬ G.Adj x (F.l i)) : F.Full x := by
  intro i
  by_contra miss
  have yl := (((F.meet sub strong ox oy xy i).resolve_left miss).resolve_left
    (nl i)).resolve_left (fun h => ny ⟨i,h⟩)
  have ne : x ≠ F.l i := fun h => miss (h ▸ (sub (F.spoke i)).symm)
  exact F.no_fork free hk ox oy (F.leaf_out i) (sub xy) yl ne wx
    ⟨i,(sub (F.spoke i)).symm⟩

theorem full8 (F : Fan G H 8) (sub : H ≤ G) (strong : StrongEdges G H)
    (free : Free G) {x y : V} (ox : F.Out x) (oy : F.Out y) (xy : H.Adj x y)
    (wx : F.Wide x) : F.Full x := by
  have narrow (z : V) (oz : F.Out z) (xz : G.Adj x z) : ¬ F.Touch z := by
    obtain ⟨i,j,ne,hi,hj⟩ := wx
    rintro ⟨a,ha⟩
    exact ne ((F.detour3 free ox oz xz hi ha).trans (F.detour3 free ox oz xz hj ha).symm)
  exact F.force_full sub strong free (by decide) ox oy xy wx (narrow y oy (sub xy))
    (fun i h => narrow _ (F.leaf_out i) h ⟨i,(sub (F.spoke i)).symm⟩)

theorem unique8 (F : Fan G H 8) (free : Free G) {x y : V}
    (ox : F.Out x) (oy : F.Out y) (fx : F.Full x) (fy : F.Full y) : x = y := by
  by_contra ne
  unfold Out at ox oy
  let v : Fin 10 → V := ![x,F.c 0,y,F.c 1,F.c 2,F.c 3,F.c 4,F.c 5,F.c 6,F.c 7]
  have inj : Function.Injective v := by
    intro a b e
    fin_cases a <;> fin_cases b <;>
      simp [v,ne,Ne.symm ne,ox,oy,fun i => (ox i).symm,fun i => (oy i).symm,
        F.c.injective.eq_iff] at e ⊢
  apply ring free v inj
  intro i
  fin_cases i
  · exact fx 0
  · exact (fy 0).symm
  · exact fy 1
  · exact F.clique 1 2 (by decide)
  · exact F.clique 2 3 (by decide)
  · exact F.clique 3 4 (by decide)
  · exact F.clique 4 5 (by decide)
  · exact F.clique 5 6 (by decide)
  · exact F.clique 6 7 (by decide)
  · exact (fx 7).symm

theorem eight_count (F : Fan G H 8) [Fintype V] [DecidableRel G.Adj] [DecidableRel H.Adj]
    {d : ℕ} (hd : 8 ≤ d) (sub : H ≤ G) (strong : StrongEdges G H)
    (free : Free G) (cap : ∀ v, G.degree v ≤ d) : H.edgeFinset.card ≤ 9*d-36 := by
  have hit (x y : V) (ox : F.Out x) (oy : F.Out y) (xy : H.Adj x y) :
      F.Full x ∨ F.Full y := by
    rcases F.wide sub strong free (by decide) ox oy xy with w|w
    · exact .inl (F.full8 sub strong free ox oy xy w)
    · exact .inr (F.full8 sub strong free oy ox xy.symm w)
  by_cases has : ∃ z, F.Out z ∧ F.Full z
  · obtain ⟨z,oz,fz⟩ := has
    have b := F.star_count sub cap z univ (fun i _ => fz i)
      (fun x y ox oy xy => (hit x y ox oy xy).imp
        (fun fx => F.unique8 free ox oz fx fz) (fun fy => F.unique8 free oy oz fy fz))
    rw [card_univ,Fintype.card_fin, show Nat.choose 8 2 = 28 by decide] at b
    omega
  · have b := F.count sub cap ∅ (by
      intro x y ox oy xy
      rcases hit x y ox oy xy with h|h
      · exact (has ⟨x,ox,h⟩).elim
      · exact (has ⟨y,oy,h⟩).elim)
    rw [card_empty, show Nat.choose 8 2 = 28 by decide] at b
    omega

end C10Profile.Fan
