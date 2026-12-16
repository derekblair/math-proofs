import MathProofs.TomarPencil.ChartOrders
import MathProofs.TomarPencil.UniformPlane

/-! Number all nine subarrays at once. A cell (u,i) meets the
vertical triples with labels (u,i,i+u,i-u). -/
namespace TomarPencil.Uniform
open Finset Mixed
open TD.Skeleton
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {T : TD P L} {S : T.Skeleton}
  {U V W X Y : Finset P} {D : Finset (Finset P)} {o x y : P} {l m : L}
  {Q : S.Selection U D o} {R : Finset L}

theorem selection (p : T.Pieces S.extra U D)
    (lines : ∀ Y ∈ D, ∀ V ∈ S.cols, S.Straight Y V o) :
    Nonempty (S.Selection U D o) := by
  have u : U ∈ S.cols := mem_erase.mpr ⟨p.ne,p.common⟩
  obtain ⟨V,i⟩ := card_pos.mp (show 0 < (S.cols.erase U).card by
    rw [card_erase_of_mem u,S.cols_card]; decide)
  obtain ⟨n,v⟩ := mem_erase.mp i
  obtain ⟨W,X,q⟩ := quad_of_pair u v n.symm
  obtain ⟨I,J,H,a,b,c,e⟩ := card_eq_three.mp p.card
  exact ⟨V,W,X,q,I,J,H,by simp [e],by simp [e],by simp [e],a,b,c,p,lines⟩

structure Columns (S : T.Skeleton) where
  col : Col → Finset P
  mem : ∀ c, col c ∈ S.cols
  inj : Function.Injective col

omit [DecidableEq L] in
theorem Columns.onto (C : Columns S) (a : V ∈ S.cols) : ∃ i, C.col i = V := by
  have eq : univ.image C.col = S.cols := eq_of_subset_of_card_le
    (image_subset_iff.mpr fun i _ => C.mem i) (by
      rw [card_image_of_injective _ C.inj,S.cols_card]; decide)
  obtain ⟨i,_,e⟩ := mem_image.mp (eq.symm ▸ a : V ∈ univ.image C.col)
  exact ⟨i,e⟩

def columns (Q : S.Selection U D o) : Columns S where
  col c := if c = 0 then U else if c = 1 then Q.V else if c = 2 then Q.W else Q.X
  mem c := by
    rcases four c with rfl|rfl|rfl|rfl
    · exact Q.quad.u
    · exact Q.quad.v
    · exact Q.quad.w
    exact Q.quad.x
  inj := by
    intro i j
    rcases four i with rfl|rfl|rfl|rfl <;> rcases four j with rfl|rfl|rfl|rfl <;>
      first | exact fun _ => rfl | exact fun h => (Q.quad.uv h).elim |
        exact fun h => (Q.quad.uw h).elim | exact fun h => (Q.quad.ux h).elim |
        exact fun h => (Q.quad.vw h).elim | exact fun h => (Q.quad.vx h).elim |
        exact fun h => (Q.quad.wx h).elim | exact fun h => (Q.quad.uv.symm h).elim |
        exact fun h => (Q.quad.uw.symm h).elim | exact fun h => (Q.quad.ux.symm h).elim |
        exact fun h => (Q.quad.vw.symm h).elim | exact fun h => (Q.quad.vx.symm h).elim |
        exact fun h => (Q.quad.wx.symm h).elim

def labels (Q : S.Selection U D o) (z : Cell) : Finset P :=
  if z.1 = 0 then Q.markAt z.2 else if z.1 = 1 then (Q.front z.2).marks else (Q.back z.2).marks

def mark (Q : S.Selection U D o) (c : Col) (j : Ix) : Finset P :=
  if c = 0 then labels Q (j,0) else Q.markAt j

abbrev AllAligned (S : T.Skeleton) (U : Finset P) (D : Finset (Finset P)) (o : P) :=
  ∀ M : S.Selection U D o, M.Aligned

theorem small (h : AllAligned S U D o) (Q : S.Selection U D o) (z : Cell) :
    Nonempty (T.Subarray S.extra (labels Q z)) ∧
    ∀ V ∈ S.cols, S.Straight (labels Q z) V o := by
  unfold labels
  split_ifs
  · exact ⟨Q.parts.small _ (Q.mark_mem _),Q.lines _ (Q.mark_mem _)⟩
  · exact ⟨⟨(Q.front z.2).uniformArray (h (Q.front z.2)).1⟩,(h _).2.2.2⟩
  exact ⟨⟨(Q.back z.2).uniformArray (h (Q.back z.2)).1⟩,(h _).2.2.2⟩

theorem side_marks (h : Q.Aligned) :
    Q.V ∩ Q.marks = Q.V ∩ Q.I ∧ Q.W ∩ Q.marks = Q.W ∩ Q.J ∧ Q.X ∩ Q.marks = Q.X ∩ Q.H := by
  have eq {V Y} (v : V ∈ S.cols) (a : Y ∈ D)
      (m : ∀ x ∈ V ∩ Y, T.freq Q.rows x = 3) : V ∩ Q.marks = V ∩ Y := by
    apply Eq.symm
    refine eq_of_subset_of_card_le (fun x i => mem_inter.mpr ⟨(mem_inter.mp i).1,
      (Q.marked v (mem_inter.mp i).1).mpr (m _ i)⟩) ?_
    rw [Q.marks_three h.1 v,(Q.parts.small _ a).some.three _ (mem_erase.mp v).2 (mem_erase.mp v).1]
  exact ⟨eq Q.quad.v Q.i (fun _ i => Q.v_freq i),eq Q.quad.w Q.j (fun _ i => Q.w_freq i),
    eq Q.quad.x Q.h (fun _ i => Q.x_freq i)⟩

theorem rotation (Q : S.Selection U D o) (i : Ix) :
    U ∩ (Q.rot i).marks = U ∩ Q.marks := by
  ext x
  simp only [mem_inter]
  refine and_congr_right fun j => ?_
  rw [(Q.rot i).marked Q.quad.u j,Q.marked Q.quad.u j]
  rcases three i with rfl|rfl|rfl
  · rfl
  · rw [show Q.rot 1 = Q.turn from rfl,Q.turn_freq (.inl j)]
  rw [show Q.rot 2 = Q.turn.turn from rfl,Q.turn.turn_freq (.inl j),Q.turn_freq (.inl j)]

theorem grid (h : AllAligned S U D o) (Q : S.Selection U D o) (c : Col) (z : Cell) :
    (columns Q).col c ∩ labels Q z = (columns Q).col c ∩ mark Q c (form c z) := by
  rcases z with ⟨u,i⟩
  rcases three u with rfl|rfl|rfl
  · rcases four c with rfl|rfl|rfl|rfl <;>
      simp [columns,labels,mark,form]
    exact (Q.shared (Q.mark_mem i)).symm
  · have a := side_marks (h (Q.front i))
    have b := rotation Q i
    rcases four c with rfl|rfl|rfl|rfl <;> simp [columns,labels,mark,form]
    · exact b
    all_goals
      rcases three i with rfl|rfl|rfl <;>
        simp (config := { decide := true }) [Selection.front,Selection.rot,Selection.markAt,
          Selection.turn] at a ⊢ <;> tauto
  have a := side_marks (h (Q.back i))
  have b := rotation Q.rev (Selection.flip i)
  rcases four c with rfl|rfl|rfl|rfl <;> simp [columns,labels,mark,form]
  · rw [show Q.back 0 = Q.rev from rfl]
    exact b
  all_goals
    rcases three i with rfl|rfl|rfl <;>
      simp (config := { decide := true }) [Selection.back,Selection.rot,Selection.markAt,
        Selection.rev,Selection.turn] at a ⊢ <;> tauto

end TomarPencil.Uniform
