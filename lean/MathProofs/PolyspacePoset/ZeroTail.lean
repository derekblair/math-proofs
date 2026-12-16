import MathProofs.PolyspacePoset.IntegratedRun

/-! Unallocated data cells act as zeros. This removes the need
to calculate or materialize the large a priori data bound when
starting from the input matrix. -/
namespace PolyspacePoset.Store.Physical
open Machine Serial

def Pads (x y : Strip) := ∃ i, y = x ++ List.replicate i false

variable {x y : Strip}

theorem Pads.length (h : Pads x y) : x.length ≤ y.length := by
  obtain ⟨i,rfl⟩ := h
  simp

theorem Pads.cons (h : Pads x y) (v : Bool) : Pads (v::x) (v::y) := by
  obtain ⟨i,rfl⟩ := h
  exact ⟨i,rfl⟩

theorem Pads.head (h : Pads x y) : y.headD false = x.headD false := by
  obtain ⟨(_|i),rfl⟩ := h
  · simp
  cases x <;> simp [List.replicate_succ]

theorem Pads.tail (h : Pads x y) : Pads x.tail y.tail := by
  obtain ⟨i,rfl⟩ := h
  cases x with
  | cons a x => exact ⟨i,rfl⟩
  | nil =>
    cases i with
    | zero => exact ⟨0,rfl⟩
    | succ i => rw [List.replicate_succ]; exact ⟨i,rfl⟩

inductive MatchesHead : Heads → Heads → Prop
  | same {t c : Script} {l x y : Strip} {a : Signal} (h : Pads x y) :
    MatchesHead ⟨t,c,l,x,a⟩ ⟨t,c,l,y,a⟩

theorem discard_matches (h : Pads x y) (c : Script) (l : Strip) (o : Op) :
    MatchesHead (discard c l x o) (discard c l y o) := by
  cases o <;> cases l <;> exact .same h

theorem act_matches (h : Pads x y) (f : Strip → Script) (c : Script)
    (l : Strip) (b : Bool) (o : Op) :
    MatchesHead (act f c l x b o) (act f c l y b o) := by
  cases o with
  | right => rw [act,act,h.head]; exact .same h.tail
  | left => exact .same (h.cons _)
  | read | nand => rw [act,act,h.head]; exact .same h
  | write => exact .same (h.tail.cons _)
  | fork => cases b <;> exact .same h
  | _ => exact .same h

theorem move_matches {a b : Heads} (h : MatchesHead a b) (f : Strip → Script) :
    MatchesHead (move f a) (move f b) := by
  cases h with
  | @same t c l x y a h =>
    cases c with
    | cons => exact .same h
    | nil =>
      cases t with
      | nil => exact .same h
      | cons o t =>
        cases a with
        | live b => exact act_matches h f t l b o
        | skip => exact discard_matches h t l o

theorem same_port (c t : Script) (l x y : Strip) (a : Signal) :
    port ⟨c,t,l,x,a⟩ = port ⟨c,t,l,y,a⟩ := by
  rcases c with _|⟨o,c⟩
  · rfl
  cases o <;> cases t <;> cases a <;> rfl

end PolyspacePoset.Store.Physical
