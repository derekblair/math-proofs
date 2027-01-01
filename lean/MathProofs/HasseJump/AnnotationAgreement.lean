import MathProofs.HasseJump.AnnotationSimulate

/-! # Agreement on the stack and on every queried word

Syntactic validity of the term is only needed later for the counting
interpretation. This simulation works even for a stack underflow.
-/

namespace HasseJump.Clique.Verifier.Sparse.Dense.Reader
open Slots.Syntax (OpCode Tape)
open Binary (Word)
attribute [local instance] rawFintype

variable {k : ℕ} [NeZero k] {b : Book} {l : Labels k}

def Tracks (l : Labels k) (s : Stack k) (u : Pile) :=
  s.1 = u.1 ∧ Aligned l s.2 u.2

theorem Describes.push (h : Describes l b) (e : Env k) {s : Stack k} {u : Pile}
    (tracks : Tracks l s u) (a : OpCode) :
    Tracks l (tick e s a) (Reader.push (context b e) u a) := by
  rcases s with ⟨o,xs⟩
  rcases u with ⟨p,ys⟩
  obtain ⟨eq,s⟩ := tracks
  change o = p at eq
  subst p
  have layout : Copies l.key (grid (Fin k) e.2.1) (keys (context b e)) :=
    h.reports.prod (Copies.same (List.range (e.2.1+1)))
  constructor
  · dsimp only [tick,Reader.push,context]
    rw [square_eq]
  · exact (s.keep a.1).cons ((h.propose e o a s).pack l.key_inj e.2.2.1 layout)

theorem Describes.fold (h : Describes l b) (e : Env k) (xs : Tape) :
    Tracks l (xs.foldl (tick e) (0,[])) (xs.foldl (Reader.push (context b e)) (0,[])) := by
  induction xs using List.reverseRecOn with
  | nil => exact ⟨rfl,Aligned.nil l⟩
  | append_singleton xs a ih =>
    rw [List.foldl_append,List.foldl_append]
    exact h.push e ih a

theorem ask_eq (h : Good k b) (q : Dense.Input k) (j : ℕ) (w : Word) :
    ask (b,data q) j w = Dense.ask q j w := by
  obtain ⟨l,desc⟩ := h
  let m := width q
  let e : Env k := (q.2.1,q.1,m+1,w)
  let p := fun u : Row (Fin k) => decide (w.length ≤ m) && pass u.1 && decide (u.2 = j)
  let r := fun u : Key => decide (w.length ≤ m) && b.1.2.2.getD u.1 false && decide (u.2 = j)
  have frames := (desc.fold e q.2.2).2 0
  exact frames.collect (m+1) (p := p) (q := r) fun u => by
    simp only [r,p,Labels.key,desc.finalBit]

end HasseJump.Clique.Verifier.Sparse.Dense.Reader
