import MathProofs.HasseJump.OrientCorrect
import MathProofs.HasseJump.OrientTime

/-! # Reading all arcs of a named directed expression

At a link, materialize the directed rectangle on the current frame only.
The resulting list can repeat arcs. Membership gives the graph relation.
-/
namespace HasseJump.Clique.Slots.Syntax.Shortcut
open HasseTreedepth Param
open Orientation (Frame Stack Displays advance writeBlock nodes)
open Compiler (annotate)

def rectangle (us : Frame) (i j : ℕ) : Tape :=
  ((us ×ˢ us).filter fun z =>
    decide (z.1.2 = i) && decide (z.2.2 = j)).map fun z => (4,z.1.1,z.2.1)

def record (_ : Unit) (fs : Stack) (a : Compiler.Node) : Tape :=
  bif decide (a.2.1 = 4) then rectangle (fs.getD 0 []) a.2.2.1 a.2.2.2 else []

def arcs (xs : Tape) := ((annotate xs).2.foldl (writeBlock record ()) ([],[])).2

def edge (xs : Tape) (x y : ℕ) :=
  xs.any fun a => decide (a.2.1 = x) && decide (a.2.2 = y)

variable {n k : ℕ} {t : Term (Fin n) (Fin k)} {us : Frame}

private theorem rectangle_iff (h : Displays Fin.val t us) (i j : Fin k) (x y : Fin n) :
    edge (rectangle us i.val j.val) x.val y.val = true ↔
      x ∈ t.verts ∧ y ∈ t.verts ∧ t.color x = i ∧ t.color y = j := by
  rw [edge,rectangle,List.any_map,List.any_eq_true]
  constructor
  · rintro ⟨⟨a,b⟩,hab,test⟩
    obtain ⟨mem,eq⟩ := List.mem_filter.mp hab
    obtain ⟨ma,mb⟩ := List.mem_product.mp mem
    obtain ⟨u,hu,rfl⟩ := h.origin a ma
    obtain ⟨v,hv,rfl⟩ := h.origin b mb
    simp only [Function.comp_apply,Bool.and_eq_true,decide_eq_true_eq,Fin.val_inj] at eq test
    obtain ⟨rfl,rfl⟩ := test
    exact ⟨hu,hv,eq⟩
  · rintro ⟨hx,hy,ei,ej⟩
    refine ⟨((x.val,(t.color x).val),(y.val,(t.color y).val)),List.mem_filter.mpr
      ⟨List.mem_product.mpr ⟨h.has x hx,h.has y hy⟩,?_⟩,?_⟩ <;> simp [ei,ej]

private theorem edge_append (l r : Tape) (x y : ℕ) :
    edge (l ++ r) x y = true ↔ edge l x y = true ∨ edge r x y = true := by
  rw [edge,List.any_append,Bool.or_eq_true] <;> rfl

theorem scan_arcs (ok : t.Valid) (b : Bool) (fs : Stack) (xs : Tape) :
    ∃ us ys, Displays Fin.val t us ∧
      (nodes t b).foldl (writeBlock record ()) (fs,xs) = (us :: fs,xs ++ ys) ∧
      ∀ x y : Fin n, edge ys x.val y.val = true ↔
        x ∈ t.verts ∧ y ∈ t.verts ∧ t.edge true x y := by
  induction t generalizing b fs xs with
  | empty i =>
    refine ⟨[],[],?_,rfl,?_⟩
    · constructor <;> simp [Term.verts]
    · simp [edge,Term.edge]
  | leaf v i =>
    refine ⟨[(v.val,i.val)],[],?_,rfl,?_⟩
    · constructor
      · intro x hx
        rw [Term.verts,Finset.mem_singleton] at hx
        subst x
        exact List.mem_cons_self
      · intro a ha
        exact ⟨v,Finset.mem_singleton_self _,(List.mem_singleton.mp ha).symm⟩
    · simp [edge,Term.edge]
  | fork l r il ir =>
    obtain ⟨ls,es,hl,el,al⟩ := il ok.1 false fs xs
    obtain ⟨rs,ds,hr,er,ar⟩ := ir ok.2.1 true (ls :: fs) (xs ++ es)
    refine ⟨_,es ++ ds,hl.join hr ok.2.2,?_,?_⟩
    · rw [nodes,List.foldl_append,List.foldl_append,el,er]
      change ((ls ++ rs) :: fs,((xs ++ es) ++ ds) ++ ([] : Tape)) = _
      rw [List.append_nil,List.append_assoc]
    · intro x y
      rw [edge_append,al,ar,Term.edge,Term.verts,Finset.mem_union,Finset.mem_union]
      tauto
  | paint i j t ih =>
    obtain ⟨vs,ys,h,eq,correct⟩ := ih ok b fs xs
    refine ⟨_,ys,h.paint i j,?_,correct⟩
    rw [nodes,List.foldl_append,eq]
    change (Orientation.repaint i.val j.val vs :: fs,(xs ++ ys) ++ ([] : Tape)) = _
    rw [List.append_nil]
  | link i j t ih =>
    obtain ⟨vs,ys,h,eq,correct⟩ := ih ok.1 b fs xs
    refine ⟨vs,ys ++ rectangle vs i.val j.val,⟨h.has,h.origin⟩,?_,?_⟩
    · rw [nodes,List.foldl_append,eq,← List.append_assoc] <;> rfl
    · intro x y
      rw [edge_append,correct,rectangle_iff h,Term.verts,Term.edge]
      simp only [Term.rect,Bool.true_eq_false,false_and,or_false]
      tauto

theorem edge_iff (ok : t.Valid) (full : ∀ x, x ∈ t.verts) (x y : Fin n) :
    edge (arcs (named t)) x.val y.val = true ↔ t.edge true x y := by
  obtain ⟨_,_,_,eq,correct⟩ := scan_arcs ok false [] []
  rw [arcs,Orientation.annotate_named ok,eq,List.nil_append]
  exact (correct x y).trans (by simp [full])

variable {M : CostModel}

theorem pts_record : PTS M fun q : Unit × Stack × Compiler.Node => record q.1 q.2.1 q.2.2 := by
  have o : PTS M fun q : Unit × Stack × Compiler.Node => q.2.2.2 := PTS.snd.snd'.snd'
  have fs : PTS M fun q : Unit × Stack × Compiler.Node => q.2.1 := PTS.snd.fst'
  have us := PTS.getD' fs (PTS.const 0) []
  have pairs := PTS.filter₂ (P := fun (q : Unit × Stack × Compiler.Node) (z : (ℕ × ℕ) × ℕ × ℕ) =>
      decide (z.1.2 = q.2.2.2.2.1) && decide (z.2.2 = q.2.2.2.2.2)) (PTS.product' us us)
    ((PTS.eq' PTS.snd.fst'.snd' (pts_up o.snd'.fst')).and'
      (PTS.eq' PTS.snd.snd'.snd' (pts_up o.snd'.snd')))
  exact PTS.cond' (PTS.eq' o.fst' (PTS.const 4))
    (PTS.map₂ (F := fun _ (z : (ℕ × ℕ) × ℕ × ℕ) => (4,z.1.1,z.2.1)) pairs
      ((PTS.const 4).pair (PTS.snd.fst'.fst'.pair PTS.snd.snd'.fst'))) (PTS.const [])

theorem pts_arcs : PTS M arcs :=
  (((PTS.const ()).pair (Compiler.pts_annotate (M := M)).snd').comp
    (Orientation.pts_blocks record pts_record)).snd'

theorem pts_edge {A : Type} [Code A] {L : A → Tape} {X Y : A → ℕ}
    (l : PTS M L) (x : PTS M X) (y : PTS M Y) : PTS M fun a => edge (L a) (X a) (Y a) :=
  pts_anyB (F := fun q : A × OpCode =>
      decide (q.2.2.1 = X q.1) && decide (q.2.2.2 = Y q.1)) l
    ((PTS.eq' PTS.snd.snd'.fst' (pts_up x)).and' (PTS.eq' PTS.snd.snd'.snd' (pts_up y)))

end HasseJump.Clique.Slots.Syntax.Shortcut
