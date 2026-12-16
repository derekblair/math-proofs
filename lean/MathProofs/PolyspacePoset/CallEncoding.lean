import MathProofs.PolyspacePoset.FrameChoice

/-! Translate the signed generator's call markers to a zero
tag. The field layout determines each record boundary, so the
explicit end markers can be dropped at emission. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial
open Volume Division
namespace Weighted

def encode : Mark → Option Mark
  | .call => some (.bit false)
  | .endArg => none
  | m => some m

def flatten (w : ℕ) (z : Source) : Adapter w where
  file s := {s with out := s.out.filterMap encode ++ z}
  pin := id
  edit c := {c with put := c.put.bind encode}
  sense := by intro s p _; cases p <;> rfl
  act := by
    intro s c
    simp only [Change.act,List.filterMap_append,List.append_assoc]
    cases c.put with
    | none => rfl
    | some m =>
      simp only [Option.bind_some,Option.toList_some,List.filterMap_cons,List.filterMap_nil]
      cases encode m <;> rfl

theorem flatten_fixed (w : ℕ) (z : Source) (p : Prog) :
    (flatten w z).program p = (flatten w []).program p := by
  induction p with
  | atom => rfl
  | seq _ _ l r => rw [Adapter.program,Adapter.program,l,r]
  | cond _ _ _ l r => rw [Adapter.program,Adapter.program,l,r]; rfl
  | loop _ _ l => rw [Adapter.program,Adapter.program,l]; rfl

def queue {s : Sample} (l : List (Signed s)) := l.flatMap fun p => false::p.tape

theorem flat_call (u : Strip) :
    (pendingCall u).filterMap encode = (false::u).map Mark.bit := by
  have a (q : Strip) : (q.map Mark.bit).filterMap encode = q.map Mark.bit := by
    induction q <;> simp_all [encode]
  simp [pendingCall,a,encode]

theorem flat_queue {s : Sample} (l : List (Signed s)) :
    (queued l).filterMap encode = (queue l).map Mark.bit := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    change (pendingCall p.tape ++ queued l).filterMap encode =
      ((false::p.tape) ++ queue l).map Mark.bit
    rw [List.filterMap_append,List.map_append,flat_call,ih]

theorem print_children {X : Type} {W : Scope X} {s : X → Sample} {p : ∀ i, Signed (s i)}
    (h : SignedRows W p) (live : ∀ i, (p i).rest ≠ []) :
    Marked W (fun i => queue (p i).children) := by
  intro b hb
  obtain ⟨t,pt,g,r⟩ := signed_calls h live b hb
  refine ⟨t,pt,(flatten g.width []).program g,?_⟩
  intro i v z h
  have a := (r i v [] h).translate (flatten g.width z) le_rfl
  rw [flatten_fixed,List.append_nil] at a
  change Runs _ (layout _ v z) (layout _ v ((queued (p i).children).filterMap encode++z)) _ at a
  rw [flat_queue] at a
  exact a

end Weighted

end PolyspacePoset.Store.Physical.Builder
