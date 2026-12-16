import MathProofs.C10StrongClique.Exterior

/-! The four eight-pair representatives have seven matched centers forming
a clique. The last matched edge reaches all seven centers between its two
ends. This section handles that edge even when its contacts are split. -/

namespace C10Profile

structure Split (G H : SimpleGraph V) where
  F : Fan G H 7
  x : V
  y : V
  ox : F.Out x
  oy : F.Out y
  nx : ∀ i, x ≠ F.l i
  ny : ∀ i, y ≠ F.l i
  edge : H.Adj x y
  span : ∀ i, G.Adj x (F.c i) ∨ G.Adj y (F.c i)

namespace Split

open Finset
variable {V : Type} {G H : SimpleGraph V} (S : Split G H)

def flip : Split G H where
  F := S.F
  x := S.y
  y := S.x
  ox := S.oy
  oy := S.ox
  nx := S.ny
  ny := S.nx
  edge := S.edge.symm
  span i := (S.span i).symm

def promote (fx : S.F.Full S.x) : Fan G H 8 where
  c := ⟨Fin.cons S.x S.F.c,Fin.cons_injective_of_injective
    (fun ⟨i,h⟩ => S.ox i h.symm) S.F.c.injective⟩
  l := ⟨Fin.cons S.y S.F.l,Fin.cons_injective_of_injective
    (fun ⟨i,h⟩ => S.ny i h.symm) S.F.l.injective⟩
  sep := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [Function.Embedding.coeFn_mk,
      Fin.cons_zero,Fin.cons_succ]
    · exact S.edge.ne
    · exact S.nx _
    · exact (S.oy _).symm
    · exact S.F.sep _ _
  clique := by
    intro i j ne
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [Function.Embedding.coeFn_mk,
      Fin.cons_zero,Fin.cons_succ]
    · exact (ne rfl).elim
    · exact fx _
    · exact (fx _).symm
    · exact S.F.clique _ _ (fun e => ne (congrArg Fin.succ e))
  spoke := by
    intro i
    cases i using Fin.cases <;> simp only [Function.Embedding.coeFn_mk,Fin.cons_zero,Fin.cons_succ]
    · exact S.edge
    · exact S.F.spoke _

theorem avoid (sub : H ≤ G) (strong : StrongEdges G H) (free : Free G)
    (tx : S.F.Touch S.x) (ty : S.F.Touch S.y)
    {a b : V} (oa : S.F.Out a) (ob : S.F.Out b) (ab : H.Adj a b)
    (wa : S.F.Wide a) (ay : a ≠ S.y) (by' : b ≠ S.y) : a = S.x ∨ b = S.x := by
  by_contra! h
  have xy := sub S.edge
  have e := sub ab
  rcases strong ab S.edge with ax|ay'|bx|byy|ax|ay'|bx|byy
  · exact h.1 ax
  · exact ay ay'
  · exact h.2 bx
  · exact by' byy
  · exact S.F.no_fork free (by decide) oa S.ox S.oy ax xy ay wa ty
  · exact S.F.no_fork free (by decide) oa S.oy S.ox ay' xy.symm h.1 wa tx
  · exact S.F.no_fork free (by decide) oa ob S.ox e bx h.1 wa tx
  · exact S.F.no_fork free (by decide) oa ob S.oy e byy ay wa ty

theorem extra (sub : H ≤ G) (strong : StrongEdges G H) (free : Free G)
    (wy : S.F.Wide S.y) {z : V} (oz : S.F.Out z) (zy : z ≠ S.y)
    (xz : H.Adj S.x z) : S.F.Full S.x := by
  have yx := sub S.edge.symm
  have nz := S.F.no_fork free (by decide) S.oy S.ox oz yx (sub xz) zy.symm wy
  have wx : S.F.Wide S.x := by
    rcases S.F.wide sub strong free (by decide) S.ox oz xz with w|⟨i,_,_,a,_⟩
    · exact w
    · exact (nz ⟨i,a⟩).elim
  exact S.F.force_full sub strong free (by decide) S.ox oz xz wx nz (fun i h =>
    S.F.no_fork free (by decide) S.oy S.ox (S.F.leaf_out i) yx h (S.ny i) wy
      ⟨i,(sub (S.F.spoke i)).symm⟩)

/-- With both ends in contact but neither universal, any wide end
must meet all exterior selected edges. -/
theorem center (sub : H ≤ G) (strong : StrongEdges G H) (free : Free G)
    (nx : ¬ S.F.Full S.x) (ny : ¬ S.F.Full S.y) (wy : S.F.Wide S.y)
    {a b : V} (oa : S.F.Out a) (ob : S.F.Out b) (ab : H.Adj a b) :
    a = S.y ∨ b = S.y := by
  have tx : S.F.Touch S.x := by
    by_contra miss
    exact ny (fun i => (S.span i).resolve_left (fun e => miss ⟨i,e⟩))
  have ty : S.F.Touch S.y := by
    by_contra miss
    exact nx (fun i => (S.span i).resolve_right (fun e => miss ⟨i,e⟩))
  by_contra! h
  have hit : a = S.x ∨ b = S.x := by
    rcases S.F.wide sub strong free (by decide) oa ob ab with w|w
    · exact S.avoid sub strong free tx ty oa ob ab w h.1 h.2
    · exact (S.avoid sub strong free tx ty ob oa ab.symm w h.2 h.1).symm
  rcases hit with rfl | rfl
  · exact nx (S.extra sub strong free wy ob h.2 ab)
  · exact nx (S.extra sub strong free wy oa h.1 ab.symm)

variable [Fintype V] [DecidableRel G.Adj] [DecidableRel H.Adj] {d : ℕ}

theorem narrow_count (sub : H ≤ G) (strong : StrongEdges G H) (free : Free G)
    (cap : ∀ v, G.degree v ≤ d) (hd : 8 ≤ d)
    (nx : ¬ S.F.Full S.x) (ny : ¬ S.F.Full S.y) (wx : ¬ S.F.Wide S.x)
    (wy : S.F.Wide S.y) : H.edgeFinset.card ≤ 8*d-27 := by
  classical
  have miss : ∃ i, ¬ G.Adj S.y (S.F.c i) := by
    unfold Fan.Full at ny
    push Not at ny
    exact ny
  obtain ⟨i,hi⟩ := miss
  have a := (S.span i).resolve_right hi
  have adj (j) (hj : j ∈ univ.erase i) : G.Adj S.y (S.F.c j) :=
    (S.span j).resolve_left fun b => wx ⟨j,i,ne_of_mem_erase hj,b,a⟩
  have t := S.F.star_count sub cap S.y (univ.erase i) adj
    (fun _ _ oa ob ab => S.center sub strong free nx ny wy oa ob ab)
  rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,
    show Nat.choose 7 2 = 21 by decide] at t
  omega

theorem upper (sub : H ≤ G) (strong : StrongEdges G H) (free : Free G)
    (cap : ∀ v, G.degree v ≤ d) (S : Split G H) :
    8 ≤ d ∧ H.edgeFinset.card ≤ target d := by
  have hd : 8 ≤ d := by
    rcases S.span 0 with h|h
    · exact S.F.core_cap sub cap 0 S.ox (S.nx 0) h
    · exact S.F.core_cap sub cap 0 S.oy (S.ny 0) h
  have high : 9*d-36 ≤ target d := by
    rcases hd.eq_or_lt with rfl|h
    · decide
    rw [tail_eq (by omega)]
  refine ⟨hd,?_⟩
  by_cases fx : S.F.Full S.x
  · exact ((S.promote fx).eight_count hd sub strong free cap).trans high
  by_cases fy : S.F.Full S.y
  · exact ((S.flip.promote fy).eight_count hd sub strong free cap).trans high
  have low : 8*d-27 ≤ target d := by
    rcases hd.eq_or_lt with rfl|h
    · decide
    omega
  apply le_trans _ low
  have w := S.F.wide sub strong free (by decide) S.ox S.oy S.edge
  by_cases wx : S.F.Wide S.x
  · by_cases wy : S.F.Wide S.y
    · have b := S.F.count sub cap {s(S.x,S.y)} (by
        intro a b oa ob ab
        have p : a = S.x ∨ b = S.x := S.flip.center sub strong free fy fx wx oa ob ab
        have q := S.center sub strong free fx fy wy oa ob ab
        rw [mem_singleton, Sym2.eq_iff]
        have ne := S.edge.ne
        grind)
      rw [card_singleton, show Nat.choose 7 2 = 21 by decide] at b
      omega
    · exact S.flip.narrow_count sub strong free cap hd fy fx wy wx
  exact S.narrow_count sub strong free cap hd fx fy wx (w.resolve_left wx)

end Split
end C10Profile
