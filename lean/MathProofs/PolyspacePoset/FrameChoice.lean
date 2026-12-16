import MathProofs.PolyspacePoset.FrameSplit

/-! Reject a failed ideal test without disturbing the
accumulator. Otherwise suspend a right interval behind the
left one, saving the accumulator for the final join. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial
open Volume Division
namespace Weighted

def checkStep : Action := fun s a u v =>
  ∃ (p : Signed s) (b q l : Part s) (z : Strip),
    b ⊆ core s ∧ q ⊆ core s ∧ l ⊆ core s ∧
    u = trial p b q [] l ++ z ∧ v = checkAt p b q l a z

theorem compile_check : Compiles checkStep := by
  intro X W s a u v m h t g
  unfold checkStep at g
  choose p b q l z hb hq hl e f using g
  obtain ⟨_,w,y,c,d,k⟩ := read_trial m (t.eq e)
  have testBit := valid_known (edge_table d) c w
  have run := print_fork (a := a) d y c w hb hq hl h
  have keep := preserve k
  apply mark_eq (mark_if testBit (print_state (a := a) h (run.cat keep))
    (print_state (a := a) h keep))
  intro i
  simp only [f i,checkAt,valid_iff (hq i) (hl i)]

def rightStep : Action := fun s x u v =>
  ∃ (p : Signed s) (b q : Part s) (a : Value s) (z : Strip), q ⊆ core s ∧
    u = wordFields a ++ (station p b q ++ z) ∧ v = state x (call p b q ++ (join s a x ++ z))

theorem compile_right : Compiles rightStep := by
  intro X W s x u v m h t g
  unfold rightStep at g
  choose p b q a z hq e f using g
  obtain ⟨r,t⟩ := read_residue (x := a) m.precision (t.eq e)
  obtain ⟨y,c,d,k⟩ := read_station m t
  have j := (Marked.fixed W (putNat 8)).cat ((marked_fields r).cat (marked_fields h))
  have run := (print_call d y c hq).cat (j.cat (preserve k))
  exact mark_eq (print_state (a := x) h run) (fun i => (f i).symm)

def joinStep : Action := fun s y u v =>
  ∃ (a x : Value s) (z : Strip),
    u = wordFields a ++ (wordFields x ++ z) ∧ v = state (a+x*y) z

theorem compile_join : Compiles joinStep := by
  intro X W s y u v m h t g
  unfold joinStep at g
  choose a x z e f using g
  obtain ⟨b,t⟩ := read_residue (x := a) m.precision (t.eq e)
  obtain ⟨c,t⟩ := read_residue (x := x) m.precision t
  have w := join_marked (x := x) (y := y) (z := a) m.precision c b h
  exact mark_eq (print_state (a := fun i => a i+x i*y i) w (preserve t)) (fun i => (f i).symm)

end Weighted

end PolyspacePoset.Store.Physical.Builder
