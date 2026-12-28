import HasseAffineFrame

/-! Issue a whole rectangular or trapezoidal band of instructions.
Each row may have its own repetition count. The code pointer is
checked by the caller before repeating a label. -/
namespace HasseCounting.Stack.Replay.Batch
open Actions

abbrev File (K : Type) := List (K × Tape)
variable {K L : Type} [DecidableEq K]

def read (k : K) : File K → Tape
  | [] => []
  | (j,w) :: s => if k = j then w else read k s

def writeTape (k : K) (t : Tape) : File K → File K
  | [] => [(k,t)]
  | (j,w) :: s => if k = j then (k,t) :: s else (j,w) :: writeTape k t s

def memory (s : File K) (i : ℕ) : Store K := fun k => bitsAt i (read k s)

theorem memory_write (k : K) (t : Tape) (s : File K) (i : ℕ) :
    memory (writeTape k t s) i = Function.update (memory s i) k (bitsAt i t) := by
  funext x
  induction s with
  | nil => by_cases h : x = k <;> simp [memory, writeTape, read, Function.update_apply, h]
  | cons p s ih =>
    obtain ⟨j,w⟩ := p
    by_cases a : k = j
    · subst j
      by_cases h : x = k <;> simp [memory, writeTape, read, Function.update_apply, h]
    · by_cases b : x = j
      · subst x
        simp [memory, writeTape, read, Function.update_apply, a, Ne.symm a]
      · simp only [memory, writeTape, a, b, ite_false, read, Function.update_apply] at ih ⊢
        exact ih

abbrev Exit (K L : Type) := Option L × File K × Path K

def prepend (n : Span) (k : K) (d : Fin 5) : Option (Exit K L) → Option (Exit K L)
  | none => none
  | some (pc,t,ds) =>
    if n = Span.one ∨ k ∉ ds.map Prod.fst then some (pc,t,(k,d) :: ds) else none

def issue (m : ℕ) (n : Span) : Code K L → File K → Option (Exit K L)
  | .jump l, s => some (some l,s,[])
  | .halt, s => some (none,s,[])
  | .put k b c, s => prepend n k (if b then 4 else 3)
      (issue m n c (writeTape k (push m n b (read k s)) s))
  | .take k f, s =>
    match pull m n (read k s) with
    | none => none
    | some (o,t) => prepend n k (popDigit o) (issue m n (f o) (writeTape k t s))

private theorem unpack_prepend {n : Span} {k : K} {d : Fin 5} {x : Option (Exit K L)}
    {pc : Option L} {t : File K} {ds : Path K} (ok : prepend n k d x = some (pc,t,ds))
    (i : ℕ) : ∃ r, ds = (k,d) :: r ∧ x = some (pc,t,r) ∧
      (n.size i = 1 ∨ k ∉ r.map Prod.fst) := by
  rcases x with _ | ⟨j,u,r⟩
  · contradiction
  rw [prepend] at ok
  split at ok
  · rename_i h
    cases ok
    refine ⟨_,rfl,rfl,?_⟩
    rcases h with rfl | h
    · left; simp [Span.size, Span.val, Span.one]
    · exact Or.inr h
  · contradiction

/-- In a row with more than one copy we may group all the edits to
each key. A single copy can still revisit a key within the instruction. -/
theorem issue_distinct {m i : ℕ} {n : Span} (more : n.size i ≠ 1)
    (c : Code K L) {s t : File K} {pc : Option L} {ds : Path K}
    (ok : issue m n c s = some (pc,t,ds)) : (ds.map Prod.fst).Nodup := by
  induction c generalizing s ds with
  | jump | halt => cases ok; exact List.nodup_nil
  | put k b q ih =>
    rw [issue] at ok
    obtain ⟨r,rfl,pass,fresh⟩ := unpack_prepend ok i
    exact List.nodup_cons.mpr ⟨fresh.resolve_left more,@ih _ _ pass⟩
  | take k f ih =>
    rw [issue] at ok
    cases eq : pull m n (read k s) with
    | none => rw [eq] at ok; contradiction
    | some x =>
      obtain ⟨o,u⟩ := x
      rw [eq] at ok
      obtain ⟨r,rfl,pass,fresh⟩ := unpack_prepend ok i
      exact List.nodup_cons.mpr ⟨fresh.resolve_left more,@ih o _ _ pass⟩

theorem issue_frames {m i : ℕ} {n : Span} (le : i ≤ m) (pos : 0 < n.val i)
    (c : Code K L) {s t : File K} {pc : Option L} {ds : Path K}
    (ok : issue m n c s = some (pc,t,ds)) :
    Frames c (memory s i) (memory t i) pc ds (n.size i) := by
  induction c generalizing s ds with
  | jump l =>
    have idle : Frames (Code.jump l) (memory s i) (memory s i) (some l) [] (n.size i) :=
      ⟨fun _ => memory s i,rfl,rfl,fun _ _ => ⟨rfl,rfl⟩⟩
    cases ok
    exact idle
  | halt =>
    have idle : Frames (Code.halt : Code K L) (memory s i) (memory s i) none [] (n.size i) :=
      ⟨fun _ => memory s i,rfl,rfl,fun _ _ => ⟨rfl,rfl⟩⟩
    cases ok
    exact idle
  | put k b q ih =>
    rw [issue] at ok
    obtain ⟨r,rfl,pass,fresh⟩ := unpack_prepend ok i
    have h := @ih _ _ pass
    rw [memory_write, push_bits le pos] at h
    exact Frames.put fresh h
  | take k f ih =>
    rw [issue] at ok
    cases eq : pull m n (read k s) with
    | none => rw [eq] at ok; contradiction
    | some x =>
      obtain ⟨o,u⟩ := x
      rw [eq] at ok
      obtain ⟨r,rfl,pass,fresh⟩ := unpack_prepend ok i
      have h := @ih o _ _ pass
      rw [memory_write] at h
      have src := pull_bits le pos eq
      cases o with
      | none =>
        change bitsAt i (read k s) = [] ∧ bitsAt i u = [] at src
        rw [src.2] at h
        exact Frames.miss fresh src.1 h
      | some b => exact Frames.take fresh src h

end HasseCounting.Stack.Replay.Batch
