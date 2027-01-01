import MathProofs.HasseJump.AnnotationTags

/-! # One pass emitting both lists for the matrix interface -/

namespace HasseJump.Clique.Verifier.Routes
open Slots.Syntax (Tape named)
open Slots.Syntax.Compiler (annotate)
open Slots.Syntax.Orientation (Frame Stack Displays advance nodes annotate_named repaint)

abbrev Env := ℕ × List ℕ
abbrev Input := Env × Tape
abbrev Output := List (List ℕ) × List ℕ

def block (e : Env) (fs : Stack) (a : Slots.Syntax.Compiler.Node) : Rows :=
  let l := fs.getD 1 []
  let r := fs.getD 0 []
  bif decide (a.2.1 = 1) then leaves e.1 a.2.2.2 else
  bif decide (a.2.1 = 2) then grid e.1 e.2 l r ++ grid e.1 e.2 r l else []

def step (e : Env) (s : Stack × Rows) (a : Slots.Syntax.Compiler.Node) :=
  (advance s.1 a,s.2 ++ block e s.1 a)

def emit (q : Input) := ((annotate q.2).2.foldl (step q.1) ([],[])).2

def read (n : ℕ) (ys : Rows) : Output := (ys.map Prod.snd,locate n (ys.map Prod.fst))

def generate (q : Input) := read q.1.1 (emit q)

variable {n k : ℕ} {t : Term (Fin n) (Fin k)}

def input (ks : List (Fin k)) (t : Term (Fin n) (Fin k)) : Input :=
  ((n,ks.map Fin.val),named t)

theorem scan_rows (ks : List (Fin k)) (ok : t.Valid) (b : Bool) (fs : Stack) (xs : Rows) :
    ∃ (us : Frame) (ys : Rows), Displays Fin.val t us ∧
      (nodes t b).foldl (step (n,ks.map Fin.val)) (fs,xs) = (us :: fs,xs ++ ys) ∧
      ys.map Prod.fst = tags (ks.map Fin.val) t ∧ ys.map Prod.snd = masks ks t := by
  induction t generalizing b fs xs with
  | empty i =>
    refine ⟨[],[],?_,rfl,rfl,rfl⟩
    constructor <;> simp [Term.verts]
  | leaf v i =>
    refine ⟨[(v.val,i.val)],leaves n v.val,?_,rfl,rfl,leaves_eq v i ks⟩
    constructor
    · intro x hx
      rw [Term.verts,Finset.mem_singleton] at hx
      subst x
      exact List.mem_cons_self
    · intro a ha
      exact ⟨v,Finset.mem_singleton_self _,(List.mem_singleton.mp ha).symm⟩
  | fork l r il ir =>
    obtain ⟨ls,lsRows,hl,el,tl,ml⟩ := il ok.1 false fs xs
    obtain ⟨rs,ds,hr,er,tr,mr⟩ := ir ok.2.1 true (ls :: fs) (xs ++ lsRows)
    let cs := ks.map Fin.val
    let grids := grid n cs ls rs ++ grid n cs rs ls
    refine ⟨ls ++ rs,(lsRows ++ ds) ++ grids,hl.join hr ok.2.2,?_,?_,?_⟩
    · rw [nodes,List.foldl_append,List.foldl_append,el,er]
      change ((ls ++ rs) :: fs,((xs ++ lsRows) ++ ds) ++ grids) = _
      simp only [List.append_assoc]
    · simp only [grids,cs,List.map_append,tl,tr,tags,grid,blankTags,List.map_map,
        Function.comp_def]
    · simp only [grids,cs,List.map_append,ml,mr,grid_eq hl hr,grid_eq hr hl]
      simp only [masks,questions,List.map_append]
  | paint i j t ih =>
    obtain ⟨us,ys,h,eq,a,c⟩ := ih ok b fs xs
    refine ⟨_,ys,h.paint i j,?_,a,c⟩
    rw [nodes,List.foldl_append,eq]
    change (repaint i.val j.val us :: fs,(xs ++ ys) ++ ([] : Rows)) = _
    rw [List.append_nil]
  | link i j t ih =>
    obtain ⟨us,ys,h,eq,a,c⟩ := ih ok.1 b fs xs
    refine ⟨us,ys,⟨h.has,h.origin⟩,?_,a,c⟩
    rw [nodes,List.foldl_append,eq]
    change (us :: fs,(xs ++ ys) ++ ([] : Rows)) = _
    rw [List.append_nil]

theorem generate_eq (ks : List (Fin k)) (ok : t.Valid) (full : ∀ x, x ∈ t.verts) :
    generate (input ks t) = (masks ks t,offsets (List.finRange n) ks.length t) := by
  obtain ⟨_,ys,_,eq,ts,ms⟩ := scan_rows ks ok false [] []
  simp only [generate,input,emit,annotate_named ok,eq,List.nil_append,read,ms,ts,
    locate_eq ks full]

end HasseJump.Clique.Verifier.Routes
