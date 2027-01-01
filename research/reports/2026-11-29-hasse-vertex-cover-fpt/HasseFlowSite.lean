import HasseFlow

/-! Locate a subflow in the original compiled program. The projection
recognises its labels without enumerating or comparing the other labels.
The continuation comes from the compiler, never from a replay witness. -/
namespace HasseCounting.Stack

variable {K L : Type} {P : Program K L} {p q : Flow K} {c : Code K Bool}

structure Site (P : Program K L) (p : Flow K) where
  addr : p.Lbl → L
  next : L
  read : L → Option p.Lbl
  read_eq : ∀ i x, read i = some x ↔ i = addr x
  placed : Placed P p addr next

namespace Site

private def left? {A B : Type} : Option (A ⊕ B) → Option A
  | some (.inl a) => some a
  | _ => none

private def right? {A B : Type} : Option (A ⊕ B) → Option B
  | some (.inr b) => some b
  | _ => none

private theorem left_eq {A B : Type} (v : Option (A ⊕ B)) (a : A) :
    left? v = some a ↔ v = some (.inl a) := by
  cases v with
  | none => simp [left?]
  | some z => cases z <;> simp [left?]

private theorem right_eq {A B : Type} (v : Option (A ⊕ B)) (b : B) :
    right? v = some b ↔ v = some (.inr b) := by
  cases v with
  | none => simp [right?]
  | some z => cases z <;> simp [right?]

def body (f : Flow (Port K)) (e : f.Lbl) : Site (framed e f.body) f where
  addr := Label.body
  next := .trim
  read
    | .body x => some x
    | _ => none
  read_eq := by intro i x; cases i <;> simp
  placed := f.placed e

def left (s : Site P (.seq p q)) : Site P p where
  addr x := s.addr (.inl x)
  next := q.entry (fun y => s.addr (.inr y)) s.next
  read i := left? (s.read i)
  read_eq i x := (left_eq _ _).trans (s.read_eq i (.inl x))
  placed x := s.placed (.inl x)

def right (s : Site P (.seq p q)) : Site P q where
  addr x := s.addr (.inr x)
  next := s.next
  read i := right? (s.read i)
  read_eq i x := (right_eq _ _).trans (s.read_eq i (.inr x))
  placed x := s.placed (.inr x)

def yes (s : Site P (.test c p q)) : Site P p where
  addr x := s.addr (.inr (.inl x))
  next := s.next
  read i := left? (right? (s.read i))
  read_eq i x := (left_eq _ _).trans ((right_eq _ _).trans (s.read_eq i (.inr (.inl x))))
  placed x := s.placed (.inr (.inl x))

def no (s : Site P (.test c p q)) : Site P q where
  addr x := s.addr (.inr (.inr x))
  next := s.next
  read i := right? (right? (s.read i))
  read_eq i x := (right_eq _ _).trans ((right_eq _ _).trans (s.read_eq i (.inr (.inr x))))
  placed x := s.placed (.inr (.inr x))

def loopBody (s : Site P (.loop c p)) : Site P p where
  addr x := s.addr (.inr x)
  next := s.addr (.inl ())
  read i := right? (s.read i)
  read_eq i x := (right_eq _ _).trans (s.read_eq i (.inr x))
  placed x := s.placed (.inr x)

/-- Inspect just the tag of a loop's test, even if the body contains
calls with no decidable equality on their control states. -/
def atTest (s : Site P (.loop c p)) (pc : Option L) : Bool :=
  (left? (pc.bind s.read)).isSome

private theorem unit_tag {A : Type} (r : Option (Unit ⊕ A)) :
    (left? r).isSome = true ↔ r = some (.inl ()) := by
  rw [← left_eq]
  cases left? r with
  | none => simp
  | some u => cases u; simp

theorem atTest_eq (s : Site P (.loop c p)) (pc : Option L) :
    s.atTest pc = true ↔ pc = some (s.addr (.inl ())) := by
  cases pc with
  | none =>
    change false = true ↔ none = some _
    simp
  | some i =>
    exact (unit_tag (A := p.Lbl) (s.read i)).trans
      ((s.read_eq i (.inl ())).trans ⟨congrArg some,Option.some.inj⟩)

end Site
end HasseCounting.Stack
