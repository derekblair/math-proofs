import MathProofs.PolyspacePoset.Renderer

/-! A serial implementation of control lookup. A taken left arm
is copied from the observed bits. The untouched suffix is kept.
No second pass over a branch is needed. -/
namespace PolyspacePoset.Store
open Machine Serial

variable {n k : ℕ}

def inspectArms (p : Machine.Matrix n) (b : Bool) (u v : ℕ) (t : Strip) : Strip × ℕ :=
  let (_,r,l) := (skipCursor p u).scan t
  if b then
    let (_,s,h) := (skipCursor p v).scan r
    (l ++ s,l.length+h.length)
  else (r,l.length)

theorem inspect_arms (p : Machine.Matrix n) (b : Bool) (u v : ℕ) (t : Strip) :
    (inspectArms p b u v t).1 = selectArm p b u v t ∧
    (inspectArms p b u v t).2 ≤ t.length := by
  obtain ⟨e,f⟩ := skip_scan p u t
  obtain ⟨g,h⟩ := skip_scan p v ((skipCursor p u).scan t).2.1
  have a := congrArg List.length f
  have d := congrArg List.length h
  rw [List.length_append] at a d
  simp only [inspectArms,selectArm,← e,← g]
  split
  · refine ⟨?_,(Nat.add_le_add_left (le_trans (Nat.le_add_right ..) d.le) _).trans a.le⟩
    have l := congrArg (List.take ((skipCursor p u).scan t).2.2.length) f
    rw [List.take_left] at l
    rw [← a,Nat.add_sub_cancel,← l]
  · exact ⟨rfl,(Nat.le_add_right ..).trans a.le⟩

def inspected {p : Machine.Matrix n} (op : Control p) (s : Online k) : Online k × ℕ × ℕ :=
  match op with
  | .test j a b =>
    let z := inspectArms p (extendData s j) a b s.1
    ((z.1,s.2),z.2,0)
  | .ask r =>
    let z := layout (expand r)
    ((z.send s.1,s.2),0,z.charge)
  | op => (perform op s,0,0)

theorem inspected_ok {p : Machine.Matrix n} (op : Control p) (s : Online k) :
    (inspected op s).1 = perform op s ∧ (inspected op s).2.1 ≤ s.1.length ∧
      (inspected op s).2.2 ≤ 2*(perform op s).1.length := by
  cases op with
  | test j a b =>
    obtain ⟨e,h⟩ := inspect_arms p (extendData s j) a b s.1
    exact ⟨congrArg (fun t => (t,s.2)) e,h,Nat.zero_le _⟩
  | ask r =>
    have h := render_bits (expand r)
    refine ⟨?_,Nat.zero_le _,?_⟩
    · simp only [inspected,perform,(renders _).2.1]
    · simp only [inspected,perform,List.length_append]
      omega
  | _ => exact ⟨rfl,Nat.zero_le _,Nat.zero_le _⟩

def serialStep (p : Machine.Matrix n) (s : Online k) : Online k × ℕ × ℕ :=
  let (op,t,q) := (wordCursor p).scan s.1
  let (r,c,w) := inspected op (t,s.2)
  (r,q.length+c,w)

theorem serial_step (p : Machine.Matrix n) (s : Online k) :
    (serialStep p s).1 = advance p s ∧ (serialStep p s).2.1 ≤ s.1.length ∧
      (serialStep p s).2.2 ≤ 2*(advance p s).1.length := by
  let z := (wordCursor p).scan s.1
  obtain ⟨e,h,w⟩ := inspected_ok z.1 (z.2.1,s.2)
  have l : z.2.2 ++ z.2.1 = s.1 := (wordCursor p).probes s.1
  constructor
  · rw [advance,← cursor_word]
    exact e
  · refine ⟨(Nat.add_le_add_left h z.2.2.length).trans (by rw [← List.length_append,l]),?_⟩
    rw [advance,← cursor_word]
    exact w

end PolyspacePoset.Store
