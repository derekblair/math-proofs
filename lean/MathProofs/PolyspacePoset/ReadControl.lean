import MathProofs.PolyspacePoset.ReadTask

/-! Scanning the instruction header and skipping arms use exactly
the same individual bit requests. -/
namespace PolyspacePoset.Store
open Machine Serial

variable {n : ℕ}

def gateCursor : BitCursor Gate :=
  pairCursor >>= fun tag =>
    match tag with
    | (some false,some b) => pure (.lit b)
    | (some true,some false) => natCursor >>= fun i => pure (.load i)
    | (some true,some true) => natCursor >>= fun i => natCursor >>= fun j => pure (.nand i j)
    | _ => pure (.lit false)

theorem cursor_gate (t : Strip) : gateCursor.read t = takeGate t := by
  rcases t with _|⟨(_|_),_|⟨(_|_),t⟩⟩ <;>
    simp only [gateCursor,BitCursor.read_bind,BitCursor.read_stop,takeGate,
      cursor_empty,cursor_short,cursor_pair,cursor_nat]

def wordCursor (p : Machine.Matrix n) : BitCursor (Control p) :=
  pairCursor >>= fun tag =>
    match tag with
    | (some false,some true) => natCursor >>= fun j => gateCursor >>= fun g => pure (.write j g)
    | (some true,some false) => taskCursor p >>= fun r => pure (.ask r)
    | (some true,some true) =>
      natCursor >>= fun j =>
      natCursor >>= fun a =>
      natCursor >>= fun b =>
      pure (.test j a b)
    | _ => pure .idle

theorem cursor_word (p : Machine.Matrix n) (t : Strip) :
    (wordCursor p).read t = fetchWord p t := by
  rcases t with _|⟨(_|_),_|⟨(_|_),t⟩⟩ <;>
    simp only [wordCursor,BitCursor.read_bind,BitCursor.read_stop,fetchWord,
      cursor_empty,cursor_short,cursor_pair,cursor_nat,cursor_gate,cursor_task]

def skipCursor (p : Machine.Matrix n) : ℕ → BitCursor Unit
  | 0 => pure ()
  | i+1 => wordCursor p >>= fun _ => skipCursor p i

theorem cursor_skip (p : Machine.Matrix n) (i : ℕ) (t : Strip) :
    (skipCursor p i).read t = ((),skipWords p i t) := by
  induction i generalizing t with
  | zero => exact BitCursor.read_stop _ _
  | succ i ih => rw [skipCursor,BitCursor.read_bind,cursor_word,ih,skipWords]

theorem skip_scan (p : Machine.Matrix n) (i : ℕ) (t : Strip) :
    let a := (skipCursor p i).scan t
    a.2.1 = skipWords p i t ∧ a.2.2 ++ a.2.1 = t :=
  ⟨congrArg Prod.snd (cursor_skip p i t),(skipCursor p i).probes t⟩

end PolyspacePoset.Store
