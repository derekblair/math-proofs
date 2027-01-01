import MathProofs.HasseJump.SlotRegisters

/-! # Local correctness without future masks

Freshness at a link lets us read the child's actual graph. In a
union, joining the banks and then dropping the bank bit realizes
the signed interleaving of the child measures.
-/
namespace HasseJump.Clique.Slots.Syntax.Compiler
open Extrema Extrema.Program CountProgram CountProgram.Builder Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V] [Nonempty V]
  {t l r : Term V ℕ} {p : Plan} {b : Bool} {m s : ℕ}

theorem atomic_row (t : Term V ℕ) (b : Bool) (base : Keeps [] p) (tiny : t.verts.card ≤ 1)
    (none : ∀ x y, ¬ t.edge true x y) (u : Row) :
    Denotes p (atom (pins t.verts (ink t b)) t.verts.card u) (valueAt t b u) := by
  have eq : active t (fun _ _ => False) = noArcs := by
    funext x y
    exact Bool.eq_false_iff.mpr fun h => none x y (active_iff.mp h).2.2.1
  rw [valueAt,content,eq]
  exact atom_spec base tiny _ _

theorem paint_row (base : Keeps [] p) (h : Stored p t b m) (i j : ℕ) (u : Row) :
    Denotes p (instructions (Fintype.card V) (b,3,i,j) (frame t m) (frame t m)
      (pins (Term.paint i j t).verts (ink (.paint i j t) b)) u)
      (valueAt (.paint i j t) b u) := by
  have a := unaryLine_spec base (ordered t b) (locate m (ordered t b)) (valueAt t b) h
    (paint_unit t.verts (ink t b) (rename i j) u)
  rw [read_content] at a
  have eq : content (.paint i j t) b =
      repaint t.verts (ink t b) (rename i j) (content t b) := by
    rw [content,Term.verts,paint_color,active_paint,paint_total]
    rfl
  rw [valueAt,eq]
  change Denotes p (unaryLine (order (ports (listing (used t)).toFinset b) (Fintype.card V))
    (locate m (order (ports (listing (used t)).toFinset b) (Fintype.card V)))
    (changeTest (ports (listing (used t)).toFinset b)
      (pins t.verts (ink (.paint i j t) b)) (rename i j) u)) _
  rw [listing_set,ports_used,paint_color]
  exact a

theorem link_row (base : Keeps [] p) (h : Stored p t b m) {i j : ℕ}
    (fresh : Irredundant (.link i j t)) (u : Row) :
    Denotes p (instructions (Fintype.card V) (b,4,i,j) (frame t m) (frame t m)
      (pins (Term.link i j t).verts (ink (.link i j t) b)) u)
      (valueAt (.link i j t) b u) := by
  let F : Later ℕ := fun _ _ => False
  have cleanChild : active t (shadow F i j) = active t F := by
    funext x y
    apply Bool.eq_iff_iff.mpr
    rw [active_iff,active_iff]
    refine ⟨fun a => ⟨a.1,a.2.1,a.2.2.1,fun e => e⟩,?_⟩
    rintro ⟨hx,hy,e,_⟩
    exact ⟨hx,hy,e,fun z => z.elim id (fun w => fresh.2 x hx y hy w.1 w.2 e)⟩
  have fillEq := shadow_fill t b F (i := i) (j := j) (fun e => e)
  have absent := shadow_fresh t b F i j
  rw [cleanChild] at fillEq absent
  have col : ink (.link i j t) b = ink t b := by funext x; rfl
  have a := unaryLine_spec base (ordered t b) (locate m (ordered t b)) (valueAt t b) h
    (connect_unit (pins t.verts (ink t b)) (b,i) (b,j) (test_unit u))
  rw [read_content] at a
  change Denotes p (unaryLine (order (ports (listing (used t)).toFinset b) (Fintype.card V))
    (locate m (order (ports (listing (used t)).toFinset b) (Fintype.card V)))
    (connect (ports (listing (used t)).toFinset b) (b,i) (b,j) (test u)))
    (total t.verts (ink (.link i j t) b) (active (.link i j t) F) (test u))
  rw [listing_set,ports_used,col,fillEq,connect_total absent]
  exact a

theorem fork_row (ok : (Term.fork l r).Valid) (hl : Stored p l false m)
    (hr : Stored p r true s) (b : Bool) (u : Row) :
    Denotes p (instructions (Fintype.card V) (b,2,0,0) (frame l m) (frame r s)
      (pins (Term.fork l r).verts (ink (.fork l r) b)) u)
      (valueAt (.fork l r) b u) := by
  have a := jointLine_spec (pins l.verts (ink l false)) (pins r.verts (ink r true))
    (ordered l false) (ordered r true) (locate m (ordered l false)) (locate s (ordered r true))
    (valueAt l false) (valueAt r true) hl hr
    (paint_unit (l.verts ∪ r.verts) (banks l r) (shift b) u)
  rw [read_content,read_content] at a
  have eq : content (.fork l r) b = combine l r b (content l false) (content r true) :=
    (combine_total ok (fun _ _ => False) b).symm
  rw [valueAt,eq]
  let X := ports (listing (used l)).toFinset false
  let Y := ports (listing (used r)).toFinset true
  let n := Fintype.card V
  change Denotes p (sortedLine (jointLine X Y (order X n) (order Y n)
    (locate m (order X n)) (locate s (order Y n))
    (changeTest (X ∪ Y) (pins (l.verts ∪ r.verts) (ink (.fork l r) b)) (shift b) u))) _
  apply sortedLine_spec
  have union : pins (l.verts ∪ r.verts) (banks l r) =
      pins l.verts (ink l false) ∪ pins r.verts (ink r true) := by
    rw [pins_union,pins_eq (banks_left l r),pins_eq (banks_right ok)]
  simp only [X,Y,listing_set,ports_used,banks_color,← union]
  exact a

end
end HasseJump.Clique.Slots.Syntax.Compiler
