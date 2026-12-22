import MathProofs.PolyspacePoset.SelectorDevice

/-! Operations on lists of component records. Expand each
record into two slots, keeping zero as the empty second slot
until the final filter. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial

def twoSlots (l : List ℕ) := l.flatMap (fun i => [sideL i,sideR i])

theorem two_length (l : List ℕ) : (twoSlots l).length = 2*l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change (sideL i::sideR i::twoSlots l).length = _
    rw [List.length_cons,List.length_cons,List.length_cons,ih]
    omega

theorem slot_read (l : List ℕ) (i : ℕ) (h : i < 2*l.length) :
    (if 0 < i-2*(i/2) then sideR (nth l (i/2)) else sideL (nth l (i/2))) =
      nth (twoSlots l) i := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
    match i with
    | 0 | 1 => rfl
    | i+2 =>
      rw [show (i+2)/2 = i/2+1 by omega,show i+2-2*(i/2+1) = i-2*(i/2) by omega]
      exact ih i (by rw [List.length_cons] at h; omega)

variable {X : Type} {W : Scope X} {l r : X → List ℕ}

theorem Span.expand (s : Span W l) : Span W (fun x => twoSlots (l x)) := by
  refine ⟨((Makes.const _ 2).mul s.len).eq (by simp [two_length]),?_⟩
  intro Y V e a i m k
  simp only [two_length] at k
  have v := s.read a m.half (fun y => by have := k y; omega)
  exact ((m.sub ((Makes.const _ 2).mul m.half)).choose v.right v.left).eq
    (fun y => slot_read _ _ (k y))

theorem Span.append (s : Span W l) (t : Span W r) : Span W (fun x => l x ++ r x) := by
  refine ⟨(s.len.add t.len).eq (by simp),?_⟩
  intro Y V e a i m _
  have d := s.len.pull a
  apply ((d.sub m).choose (read_any (s.pull a) m) (read_any (t.pull a) (m.sub d))).eq
  intro y
  simp only [nth,Nat.sub_pos_iff_lt]
  split
  next h => rw [List.getElem?_append_left h]
  next h => rw [List.getElem?_append_right (le_of_not_gt h)]

theorem Span.positives (s : Span W l) :
    Span W (fun x => (l x).filter (fun i => decide (0 < i))) :=
  s.filter (p := fun _ i => decide (0 < i)) (fun _ _ h => h.test)

end PolyspacePoset.Store.Physical.Builder
