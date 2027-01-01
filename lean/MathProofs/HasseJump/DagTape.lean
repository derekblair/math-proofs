import MathProofs.HasseJump.DagCross

/-! # Emitting the exact transitive reduction on the original cut tree

The input links have already contributed to the path matrix. Each
union installs its cross covers before the two passes of paints.
-/
namespace HasseJump.Clique.Slots.Syntax.Shortcut
open HasseTreedepth Param
open Orientation (Frame Stack Displays repaint nodes writeBlock)
open Compiler (annotate)
open Dag (assemble width)

def merge (e : Config) (b : Bool) (l r : Frame) : Tape :=
  let old := decorate e 1 l ++ decorate e 2 r
  (2,0,0) :: (connect e.1 old ++ reroute e.1.N b old (decorate e 0 (l ++ r)))

def rename (e : Config) (b : Bool) (i j : ℕ) (r : Frame) : Tape :=
  reroute e.1.N b (decorate e (1+b.toNat) r) (decorate e 0 (repaint i j r))

def emit (e : Config) (fs : Stack) (a : Compiler.Node) : Tape :=
  let i := a.2.2.1
  let j := a.2.2.2
  let r := fs.getD 0 []
  bif decide (a.2.1 = 0) then [(0,name e [] (1+a.1.toNat) (0,i),0)] else
  bif decide (a.2.1 = 1) then [(1,name e [(j,i)] (1+a.1.toNat) (j,i),j)] else
  bif decide (a.2.1 = 2) then merge e a.1 (fs.getD 1 []) r else
  bif decide (a.2.1 = 3) then rename e a.1 i j r else []

def translate (q : Source) : Source :=
  (width q.1,q.2.1,((annotate q.2.2).2.foldl (writeBlock emit (config (matrix q) q.1))
    ([],[])).2)

variable {P : PosetCode} {k : ℕ} {D : Fin P.N → Fin P.N → Prop}
  {t : Term (Fin P.N) (Fin k)}

private theorem empty_code (P : PosetCode) (i : Fin k) (b : Bool) :
    name (config P k) [] (1+b.toNat) (0,i.val) = code (some b,i,∅,∅) := by
  have zero (d : Bool) : contacts (config P k) [] 0 d = mask (∅ : Finset (Fin k)) := by
    dsimp only [contacts,config,mask]
    rw [← List.map_coe_finRange_eq_range,List.map_map]
    simp
  rw [name,zero,zero]
  change pack k i.val (readBits (4^k) (bits (i,∅,∅))) _ = _
  rw [readBits_eq _ _ (bits_lt _).le] <;> rfl

variable [IsStrictOrder _ P.rel]

private theorem merge_code {l r : Term (Fin P.N) (Fin k)} {ls rs : Frame}
    (reach : ∀ x y, P.rel x y ↔ Relation.TransGen D x y)
    (ctx : (Term.fork l r).Context true D)
    (hl : Displays Fin.val l ls) (hr : Displays Fin.val r rs) (b : Bool) :
    let out := fun (t : Term (Fin P.N) (Fin k)) s => encode Fin.val code (assemble (List.finRange P.N) P.rel t s)
    out (.fork l r) b = (out l false ++ out r true) ++ merge (config P k) b ls rs := by
  let xs := List.finRange P.N
  let L := assemble xs P.rel l false
  let R := assemble xs P.rel r true
  have all : ∀ x, x ∈ xs := by simp [xs]
  have left : Dag.Compiled P.rel l false L := Dag.assemble_spec all reach l ctx.left false
  have right : Dag.Compiled P.rel r true R := Dag.assemble_spec all reach r ctx.right true
  have sep : ∀ x ∈ L.verts, x ∉ R.verts := by
    rw [left.support,right.support]
    exact ctx.valid.2.2
  have old := (decorate_eq hl left).join (decorate_eq hr right) sep
  have ready := (Dag.split_fork reach ctx left right).join all
  have tail := assign_code (hl.join hr ctx.valid.2.2) (connected old _) ready b
  dsimp only
  rw [assemble,tail,connect_code (P := P) old,encode]
  simp only [merge,List.append_assoc,List.singleton_append] <;> rfl

theorem scan_term (reach : ∀ x y, P.rel x y ↔ Relation.TransGen D x y)
    (ctx : t.Context true D) (b : Bool) (fs : Stack) (xs : Tape) :
    ∃ us, Displays Fin.val t us ∧
      (nodes t b).foldl (writeBlock emit (config P k)) (fs,xs) =
        (us :: fs,xs ++ encode Fin.val code (assemble (List.finRange P.N) P.rel t b)) := by
  induction t generalizing b fs xs with
  | empty i =>
    refine ⟨[],?_,?_⟩
    · constructor <;> simp [Term.verts]
    · change (([] : Frame) :: fs,xs ++ [(0,name (config P k) [] (1+b.toNat) (0,i.val),0)]) = _
      rw [empty_code] <;> rfl
  | leaf x i =>
    have h : Displays Fin.val (.leaf x i) [(x.val,i.val)] := by
      constructor
      · intro y hy
        rw [Term.verts,Finset.mem_singleton] at hy
        subst y
        exact List.mem_cons_self
      · intro a ha
        exact ⟨x,Finset.mem_singleton_self _,(List.mem_singleton.mp ha).symm⟩
    refine ⟨_,h,?_⟩
    change ([(x.val,i.val)] :: fs,xs ++
      [(1,name (config P k) [(x.val,i.val)] (tag (some b))
        (x.val,((Term.leaf x i).color x).val),x.val)]) = _
    rw [name_eq (P := P) h] <;> rfl
  | fork l r il ir =>
    let L := assemble (List.finRange P.N) P.rel l false
    let R := assemble (List.finRange P.N) P.rel r true
    obtain ⟨ls,hl,el⟩ := il ctx.left false fs xs
    obtain ⟨rs,hr,er⟩ := ir ctx.right true (ls :: fs) (xs ++ encode Fin.val code L)
    refine ⟨_,hl.join hr ctx.valid.2.2,?_⟩
    have merged := merge_code reach ctx hl hr b
    dsimp only at merged
    rw [nodes,List.foldl_append,List.foldl_append,el,er,merged]
    change ((ls ++ rs) :: fs,(xs ++ encode Fin.val code L ++ encode Fin.val code R) ++
      merge (config P k) b ls rs) = _
    simp only [List.append_assoc,L,R]
  | paint i j t ih =>
    obtain ⟨us,h,eq⟩ := ih ctx.paint b fs xs
    have child := Dag.assemble_spec (xs := List.finRange P.N) (by simp) reach t ctx.paint b
    have ready := child.paint_pending reach ctx.paint.outside i j
    refine ⟨_,h.paint i j,?_⟩
    rw [nodes,List.foldl_append,eq,assemble,assign_code (h.paint i j) (decorate_eq h child)
      ready b,← List.append_assoc] <;> rfl
  | link i j t ih =>
    obtain ⟨us,h,eq⟩ := ih ctx.link b fs xs
    refine ⟨us,⟨h.has,h.origin⟩,?_⟩
    rw [nodes,List.foldl_append,eq,assemble]
    change (us :: fs,(xs ++ encode Fin.val code (assemble (List.finRange P.N) P.rel t b)) ++
      ([] : Tape)) = _
    rw [List.append_nil]

end HasseJump.Clique.Slots.Syntax.Shortcut
