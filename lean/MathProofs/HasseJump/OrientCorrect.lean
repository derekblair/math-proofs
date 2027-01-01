import MathProofs.HasseJump.OrientTape

/-! # Exact agreement with the semantic orientation at every cut -/
namespace HasseJump.Clique.Slots.Syntax.Orientation
open HasseTreedepth Param

variable {k : ℕ} {P : PosetCode}

private theorem singleton (x : Fin P.N) (i : Fin k) :
    Displays Fin.val (.leaf x i) [(x.val,i.val)] := by
  constructor
  · intro y hy
    rw [Term.verts,Finset.mem_singleton] at hy
    subst y
    exact List.mem_cons_self
  · intro a ha
    exact ⟨x,Finset.mem_singleton_self _,(List.mem_singleton.mp ha).symm⟩

theorem scan_term [IsStrictOrder _ P.rel] {t : Term (Fin P.N) (Fin k)}
    (ctx : t.Context false (und (Covers P.rel))) (b : Bool) (fs : Stack) (xs : Tape) :
    ∃ us, Displays Fin.val t us ∧
      (nodes t b).foldl (step (P,k)) (fs,xs) =
        (us :: fs,xs ++ encode Fin.val code (directedTerm (Covers P.rel) (Clique.palette k) t b)) := by
  induction t generalizing b fs xs with
  | empty i =>
    refine ⟨[],?_,rfl⟩
    constructor <;> simp [Term.verts]
  | leaf x i =>
    have h := singleton (P := P) x i
    refine ⟨_,h,?_⟩
    change ([(x.val,i.val)] :: fs,xs ++
      [(1,pack (i.val,b,outside P [(x.val,i.val)] x.val),x.val)]) = _
    rw [h.outside_eq (P := P) x]
    rfl
  | fork l r il ir =>
    let L := directedTerm (Covers P.rel) (Clique.palette k) l false
    let R := directedTerm (Covers P.rel) (Clique.palette k) r true
    obtain ⟨ls,hl,el⟩ := il ctx.left false fs xs
    obtain ⟨rs,hr,er⟩ := ir ctx.right true (ls :: fs) (xs ++ encode Fin.val code L)
    have left : Tracks (Covers P.rel) l false L := convert_tracks palette_all l ctx.left false
    have right : Tracks (Covers P.rel) r true R := convert_tracks palette_all r ctx.right true
    have sep : ∀ x ∈ L.verts, x ∉ R.verts := by
      rw [left.support,right.support]
      exact ctx.valid.2.2
    have both := (hl.faces_eq (P := P) left).join (hr.faces_eq (P := P) right) sep
    refine ⟨_,hl.join hr ctx.valid.2.2,?_⟩
    rw [nodes,List.foldl_append,List.foldl_append,el,er,directedTerm,
      both.passes_eq (P := P) b,encode]
    change ((ls ++ rs) :: fs,
      (xs ++ encode Fin.val code L ++ encode Fin.val code R) ++
        ((2,0,0) :: passes P k b (faces P false ls ++ faces P true rs))) = _
    simp only [List.append_assoc,List.singleton_append]
  | paint i j t ih =>
    obtain ⟨us,h,eq⟩ := ih ctx.paint b fs xs
    refine ⟨_,h.paint i j,?_⟩
    rw [nodes,List.foldl_append,eq,directedTerm,
      paints_code _ _ _ _ (change_eq i j),← shades_eq,← List.append_assoc]
    rfl
  | link i j t ih =>
    obtain ⟨us,h,eq⟩ := ih ctx.link b fs xs
    refine ⟨us,⟨h.has,h.origin⟩,?_⟩
    rw [nodes,List.foldl_append,eq,directedTerm]
    change (us :: fs,(xs ++ encode Fin.val code
      (directedTerm (Covers P.rel) (Clique.palette k) t b)) ++ ([] : Tape)) = _
    rw [List.append_nil]

def directed (P : PosetCode) (t : Term (Fin P.N) (Fin k)) :=
  Compiler.number index (orient P.rel t)

theorem translate_eq [IsStrictOrder _ P.rel] {t : Term (Fin P.N) (Fin k)}
    (h : t.Presents false (und (Covers P.rel))) :
    translate (P,k,named t) = source (directed P t) := by
  obtain ⟨_,_,eq⟩ := scan_term (P := P) h.context false [] []
  dsimp only [translate]
  rw [annotate_named h.1,eq,List.nil_append]
  unfold source named directed
  rw [Compiler.encode_number]
  rfl

theorem directed_covers [IsStrictOrder _ P.rel] {t : Term (Fin P.N) (Fin k)}
    (h : t.Presents false (und (Covers P.rel))) :
    (directed P t).Presents true (Covers P.rel) :=
  Compiler.number_presents index_injective (orient_correct h).1

theorem translate_length [IsStrictOrder _ P.rel] {t : Term (Fin P.N) (Fin k)}
    (h : t.Presents false (und (Covers P.rel))) :
    (translate (P,k,named t)).2.2.length ≤ t.nodes * (4*k+1)^2 := by
  rw [translate_eq (P := P) h]
  dsimp only [source,named,directed]
  rw [Compiler.encode_number,encode_length]
  exact (orient_correct h).2.2

end HasseJump.Clique.Slots.Syntax.Orientation
