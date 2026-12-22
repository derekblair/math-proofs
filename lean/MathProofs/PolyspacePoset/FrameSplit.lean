import MathProofs.PolyspacePoset.FrameBases

/-! Begin the scan at zero. At each remaining label, put
the exclusion and inclusion frames on the same stack in the
order of the two recursive calls of scan. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial
open Volume Division
namespace Weighted

def splitStep : Action := fun s _ u v =>
  ∃ (p : Signed s) (b q : Part s) (z : Strip), u = station p b q ++ z ∧
    v = state (0 : Value s) (search p b q (names s q) ∅ ++ z)

theorem compile_split : Compiles splitStep := by
  intro X W s a u v m _ t h
  unfold splitStep at h
  choose p b q z g e using h
  obtain ⟨r,w,d,k⟩ := read_station m (t.eq g)
  have empty : Rows W (s := s) (fun _ => ∅) :=
    (empty_keys W).eq (fun i => (row_nil (s i)).symm)
  have j := print_search (xs := fun i => names (s i) (q i)) d r w w empty
  exact mark_eq (print_state (a := fun i => (0 : Value (s i))) (zero_marked m.precision)
    (j.cat (preserve k))) (fun i => (e i).symm)

def pickStep : Action := fun s a u v =>
  ∃ (p : Signed s) (b q : Part s) (x : Vertex s) (xs : Names s) (l : Part s) (z : Strip),
    l ⊆ core s ∧ u = trial p b q (x::xs) l ++ z ∧ v = state a (both p b q x xs l ++ z)

theorem compile_pick : Compiles pickStep := by
  intro X W s a u v m h t g
  unfold pickStep at g
  choose p b q x xs l z j e f using g
  obtain ⟨r,w,y,c,d,k⟩ := read_trial m (t.eq e)
  have head : Makes W (fun i => (vertexKey (s i)).code (x i)) := r.head
  have tail : Span W (fun i => keys (s i) (xs i)) := r.tail
  have add := insert_rows (x := x) d.core w j head
  have pair := (print_search d y c tail w).cat (print_search d y c tail add)
  apply mark_eq (print_state (a := a) h (pair.cat (preserve k)))
  intro i
  rw [f i]; rfl

end Weighted

end PolyspacePoset.Store.Physical.Builder
