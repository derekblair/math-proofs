import MathProofs.PolyspacePoset.ControlTape

/-! Online execution. The state consists of a control bit string
and a fixed number of data bits. The empty control string halts.
Only the request at the front may generate instructions. -/
namespace PolyspacePoset.Store
open Machine Serial

abbrev Online (k : ℕ) := Strip × (Fin k → Bool)

variable {n k room i u v w : ℕ} {p : Machine.Matrix n} {s t r : Online k}
  {x y : Strip} {m : Memory}

def restrictTo (k : ℕ) (t : Strip) (m : Memory) : Online k := (t,fun a => m a.val)

def extendData (s : Online k) : Memory :=
  fun i => if h : i < k then s.2 ⟨i,h⟩ else false

theorem same_data (k : ℕ) (x : Strip) (m : Memory) :
    Agree k (extendData (restrictTo k x m)) m := fun _ h => dite_eq_left h

def perform (op : Control p) (s : Online k) : Online k :=
  match op with
  | .idle => s
  | .write j g =>
    let b := g.read (extendData s)
    (s.1,fun a => if a.val = j then b else s.2 a)
  | .ask z => (flatten (expand z) ++ s.1,s.2)
  | .test j a b => (selectArm p (extendData s j) a b s.1,s.2)

def advance (p : Machine.Matrix n) (s : Online k) : Online k :=
  let (op,t) := fetchWord p s.1
  perform op (t,s.2)

theorem halted (p : Machine.Matrix n) (b : Fin k → Bool) :
    advance p ([],b) = ([],b) := rfl

theorem fetch_step (k : ℕ) (op : Control p) (t : Strip) (m : Memory) :
    advance p (restrictTo k (emitWord op ++ t) m) = perform op (restrictTo k t m) := by
  simp only [advance,restrictTo,fetch_emit]

theorem write_step {g : Gate} (h : g.high ≤ k) (p : Machine.Matrix n) (i : ℕ)
    (t : Strip) (m : Memory) :
    advance p (restrictTo k (emitWord (p := p) (.write i g) ++ t) m) =
      restrictTo k t (store m i (g.read m)) := by
  rw [fetch_step,perform,(same_data k t m).gate h]
  rfl

theorem test_step (h : i < k) (a : Aligned p u x) (b : Aligned p v y) (t : Strip) (m : Memory) :
    advance p (restrictTo k (emitWord (p := p) (.test i u v) ++ x ++ y ++ t) m) =
      restrictTo k ((if m i then x else y) ++ t) m := by
  rw [List.append_assoc,List.append_assoc,fetch_step,perform,same_data k _ m i h]
  simp only [restrictTo,select_aligned a b]

/-- Peak control space at every intermediate step, including
immediately after a request. Time is an upper bound. -/
def Within (p : Machine.Matrix n) (room u : ℕ) (s t : Online k) :=
  ∃ a ≤ u, (advance p)^[a] s = t ∧ ∀ b ≤ a, ((advance p)^[b] s).1.length ≤ room

theorem Within.more (g : Within p room u s t) (h : u ≤ w) : Within p room w s t := by
  obtain ⟨a,b,c,d⟩ := g
  exact ⟨a,b.trans h,c,d⟩

theorem Within.trans (g : Within p room u s t) (h : Within p room v t r) :
    Within p room (u+v) s r := by
  obtain ⟨a,b,rfl,d⟩ := g
  obtain ⟨i,j,e,f⟩ := h
  refine ⟨i+a,by omega,by rw [Function.iterate_add_apply,e],?_⟩
  intro l hl
  by_cases m : l ≤ a
  · exact d l m
  rw [← Nat.sub_add_cancel (show a ≤ l by omega),Function.iterate_add_apply]
  exact f _ (by omega)

theorem Within.prepend (g : Within p room u t r) (size : s.1.length ≤ room)
    (e : advance p s = t) : Within p room (u+1) s r := by
  obtain ⟨a,b,c,d⟩ := g
  refine ⟨a+1,by omega,by rw [Function.iterate_succ_apply,e,c],?_⟩
  rintro (_|l) hl
  · exact size
  rw [Function.iterate_succ_apply,e]
  exact d _ (by omega)

theorem one_step {t : Strip} {m' : Memory} (size : x.length ≤ room) (lt : t.length ≤ room)
    (e : advance p (restrictTo k x m) = restrictTo k t m') :
    Within p room 1 (restrictTo k x m) (restrictTo k t m') :=
  Within.prepend ⟨0,le_rfl,rfl,by intro j hj; rw [Nat.eq_zero_of_le_zero hj]; exact lt⟩ size e

end PolyspacePoset.Store
