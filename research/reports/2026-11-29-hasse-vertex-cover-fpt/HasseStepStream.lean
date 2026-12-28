import HasseStepRestore
import HasseStepOverlay

/-! A single left-to-right pass over run lengths with no list of
expanded events. Saved edges reset the sparse overlay. Every omitted
edge needs one original instruction, even between two hidden phases. -/
namespace HasseCounting.Stack.Replay.Restore
open Projection

variable {K L E A : Type} [DecidableEq K]

def times (g : A → E → A) (e : E) : ℕ → A → A
  | 0, a => a
  | n+1, a => times g e n (g a e)

def consume (g : A → E → A) (bs : Blocks E) (a : A) : A :=
  bs.foldl (fun b x => times g x.2 x.1 b) a

theorem consume_eq (g : A → E → A) (bs : Blocks E) (a : A) :
    consume g bs a = (decode bs).foldl g a := by
  have repeat_eq (e : E) (n : ℕ) (b : A) : times g e n b = (List.replicate n e).foldl g b := by
    induction n generalizing b with
    | zero => rfl
    | succ n ih =>
      rw [times, List.replicate_succ, List.foldl_cons, ih]
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    change consume g bs (times g b.2 b.1 a) =
      (List.replicate b.1 b.2 ++ decode bs).foldl g a
    rw [ih, repeat_eq, List.foldl_append]

variable (P : Program K L) (keep : E → Option (Edge K L)) (f : Watch K L A)

def accept (r : Option (A × Frame K L)) (event : E) : Option (A × Frame K L) :=
  match r with
  | none => none
  | some (a,v) =>
    match keep event with
    | some e => some (f a e.1 e.2, save e.2)
    | none => (stepOver P v).map fun w => (f a v.current w.current, w)

/-- This also accepts a prefix ending at any internal instruction.
The result carries the last decoded state for the next block. -/
theorem consume_linked (see : Edge K L → E)
    (faithful : ∀ e, keep (see e) = some e ∨ keep (see e) = none)
    {c d : Config K L} {es : List (Edge K L)} {bs : Blocks E}
    (links : Linked P c es d) (encoded : decode bs = es.map see)
    (a : A) (v : Frame K L) (start : v.current = c) :
    ∃ w : Frame K L, w.current = d ∧
      consume (accept P keep f) bs (some (a,v)) =
        some (es.foldl (fun b e => f b e.1 e.2) a, w) := by
  rw [consume_eq, encoded]
  clear encoded bs
  induction es generalizing c a v with
  | nil =>
    change c = d at links
    exact ⟨v, start.trans links, rfl⟩
  | cons e es ih =>
    obtain ⟨src, step, tail⟩ := links
    subst c
    have one : ∃ u : Frame K L, u.current = e.2 ∧
        accept P keep f (some (a,v)) (see e) = some (f a e.1 e.2, u) := by
      rcases faithful e with direct | erased
      · refine ⟨save e.2, save_current _, ?_⟩
        simp only [accept, direct]
      · have issued := step_over P v
        rw [start, step] at issued
        cases he : stepOver P v with
        | none => rw [he] at issued; cases issued
        | some u =>
          rw [he, Option.map_some] at issued
          have dest := Option.some.inj issued
          refine ⟨u, dest, ?_⟩
          simp only [accept, erased, he, Option.map_some, start, dest]
    obtain ⟨u, dest, issued⟩ := one
    rw [List.map_cons, List.foldl_cons, issued, List.foldl_cons]
    exact ih (c := e.2) (v := u) (a := f a e.1 e.2) tail dest

end HasseCounting.Stack.Replay.Restore
