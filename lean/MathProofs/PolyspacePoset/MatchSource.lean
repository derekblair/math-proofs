import MathProofs.PolyspacePoset.MatchMatrix

/-! Obtain the vertex list and the edge tests from the
matrix. The original comparisons orient the first matching. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial
open Volume

def orderedKey (s : Sample) (i : ℕ) :=
  if 0 < sideR i then
    if lessKey s (sideL i) (sideR i) then i else joint (sideR i) (sideL i)
  else i

theorem ordered_key (s : Sample) (c : Component (Vertex s)) :
    orderedKey s ((vertexKey s).up.code c) = (vertexKey s).up.code (orient c) := by
  cases c with
  | single x => simp [orderedKey,Keying.up,recordOf,orient]
  | pair x y =>
    simp only [orderedKey,Keying.up,recordOf,left_joint,right_joint,(vertexKey s).pos,
      ite_true,less_key,orient]
    split <;> rfl

theorem vertex_short : ShortKeys Sample.n vertexKey :=
  ⟨_,.var,fun _ x => x.index.isLt⟩

theorem matrixFlags_length (s : Sample) : (matrixFlags s).length = s.n*s.n := by simp [matrixFlags,matrixBits]

theorem flag_size (s : Sample) : (flagTape s).length ≤ 3*(s.n*s.n) := by
  rw [← matrixFlags_length,matrixFlags]
  simp only [flagTape,matrixFlags,List.length_map]
  induction matrixBits s with
  | nil => simp [fieldsOf]
  | cons b l ih =>
    simp only [List.map_cons,fieldsOf,List.flatMap_cons,List.length_append,nat_len,
      List.length_cons] at *
    cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

theorem flag_short : ShortTape Sample.n flagTape :=
  ⟨_,(Poly.const 3).mul (Poly.var.mul .var),flag_size⟩

variable {X : Type} {W : Scope X} {s : X → Sample}

theorem point_source (m : Makes W (fun x => (s x).n)) :
    Span W (fun x => (points (s x)).map (vertexKey (s x)).code) := by
  have h := (span_numbered m).map (f := fun _ => Nat.succ) (fun _ _ k => k.succ)
  exact h.eq (fun x => by simp [ids,points,vertexKey,Function.comp_def]; rfl)

theorem less_source (m : Makes W (fun x => (s x).n)) (t : AtField W (fun x => flagTape (s x))) :
    Edges W (fun x => lessKey (s x)) := by
  have a := AtField.labels (l := fun x => matrixFlags (s x)) (r := fun _ => [])
    ((m.mul m).eq (fun x => (matrixFlags_length _).symm)) (t.eq (by simp [flagTape]))
  intro Y V e d i j h k
  exact (read_any (a.1.pull d)
    (((h.sub (.const _ 1)).mul (m.pull d)).add (k.sub (.const _ 1)))).test

theorem adjacent_source (g : Edges W (fun x => lessKey (s x))) :
    Edges W (fun x => adjacentKey (s x)) :=
  fun d _ _ h k => (g d h k).or (g d k h)

theorem ordered_source (g : Edges W (fun x => lessKey (s x))) :
    Maps W (fun x => orderedKey (s x)) :=
  fun d _ h => h.right.choose ((g d h.left h.right).cond h (h.right.joint h.left)) h

end PolyspacePoset.Store.Physical.Builder
