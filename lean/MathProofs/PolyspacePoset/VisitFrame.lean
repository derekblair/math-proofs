import MathProofs.PolyspacePoset.CallEncoding

/-! Expanding a signed request leaves the accumulator
untouched. A leaf evaluates the full interval before its
deposit. The saved request still supplies both gate lists. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial
open Volume Division
namespace Weighted

def descend {s : Sample} (p : Signed s) (a : Value s) :=
  call p ∅ (core s) ++ deposit p a

def visitStep : Action := fun s a u v =>
  ∃ (p : Signed s) (z : Strip), u = p.tape ++ z ∧
    v = state a ((if p.rest = [] then descend p a else queue p.children) ++ z)

theorem print_descent {X : Type} {W : Scope X} {s : X → Sample} {p : ∀ i, Signed (s i)}
    {a : ∀ i, Value (s i)} (r : SignedRows W p) (h : Marked W (fun i => bits (a i))) :
    Marked W (fun i => descend (p i) (a i)) := by
  have b : Rows W (s := s) (fun _ => ∅) := (empty_keys W).eq (fun i => (row_nil _).symm)
  have q : Rows W (fun i => core (s i)) := r.core.eq (fun _ => (row_core _).symm)
  exact (print_call r b q (fun _ => Finset.Subset.refl _)).cat
    ((Marked.fixed W (putNat 9)).cat ((marked_fields h).cat (print_signed r)))

theorem compile_visit : Compiles visitStep := by
  intro X W s a u v m h t g
  unfold visitStep at g
  choose p z e f using g
  have tp := t.eq e
  obtain ⟨r,k⟩ := read_signed m tp
  have q : Marked W (fun i => if (p i).rest = [] then descend (p i) (a i)
      else queue (p i).children) := by
    apply guarded r.rest.len (fun i => (p i).rest ≠ []) (by simp [List.length_pos_iff])
    · let j := @Subtype.val X (fun i => (p i).rest ≠ [])
      have d := subset W j
      have w := (read_signed (s := s ∘ j) (p := fun i => p (j i))
        (m.pull d) (field_pull tp d)).1
      exact mark_eq (print_children w (fun i => i.property))
        (fun i => (ite_eq_right i.property).symm)
    · let j := @Subtype.val X (fun i => ¬ (p i).rest ≠ [])
      have d := subset W j
      exact mark_eq (PrintsAt.pull (print_descent (a := a) r h) d)
        (fun i => (ite_eq_left (not_not.mp i.property)).symm)
  exact mark_eq (print_state (a := a) h (q.cat (preserve k))) (fun i => (f i).symm)

def depositStep : Action := fun s x u v =>
  ∃ (p : Signed s) (a : Value s) (z : Strip),
    u = wordFields a ++ (p.tape ++ z) ∧ v = state (p.deposit a x) z

theorem compile_deposit : Compiles depositStep := by
  intro X W s x u v m h t g
  unfold depositStep at g
  choose p a z e f using g
  obtain ⟨b,t⟩ := read_residue (x := a) m.precision (t.eq e)
  obtain ⟨r,k⟩ := read_signed m t
  have j := join_marked (n := fun i => precision (s i).n) (x := fun i => (p i).term.coeff)
    (z := a) (y := x) m.precision r.coeff b h
  have w : Marked W (fun i => bits ((p i).deposit (a i) (x i))) := by
    apply mark_eq (mark_if (signed_enabled r) j b)
    intro i
    unfold Signed.deposit
    split <;> rfl
  exact mark_eq (print_state (a := fun i => (p i).deposit (a i) (x i)) w (preserve k))
    (fun i => (f i).symm)

end Weighted

end PolyspacePoset.Store.Physical.Builder
