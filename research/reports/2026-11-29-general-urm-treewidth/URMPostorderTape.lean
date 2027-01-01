import URMTableOrder

namespace URMChoice.Postorder

/-- A single bounded LIFO bit file. The cap includes the free suffix
of the preallocated array. Pop moves its frontier, push overwrites one
free cell. Two units per bit, including the frontier move. -/
inductive Path (cap : ℕ) : List Bool → ℕ → List Bool → Prop where
  | stop {x : List Bool} (fit : x.length ≤ cap) : Path cap x 0 x
  | pop {x y : List Bool} {n} (bit : Bool) (fit : x.length < cap)
      (tail : Path cap x n y) : Path cap (bit :: x) (2+n) y
  | push {x y n} (bit : Bool) (tail : Path cap (bit :: x) n y) : Path cap x (2+n) y

variable {cap : ℕ} {x y z : List Bool} {n m : ℕ}

theorem Path.bounded (h : Path cap x n y) : x.length ≤ cap ∧ y.length ≤ cap := by
  induction h with
  | stop fit => exact ⟨fit,fit⟩
  | pop bit fit _ ih => exact ⟨fit,ih.2⟩
  | push bit _ ih =>
    rw [List.length_cons] at ih
    exact ⟨by omega,ih.2⟩

theorem Path.append (p : Path cap x n y) (q : Path cap y m z) :
    Path cap x (n+m) z := by
  induction p with
  | stop => simpa using q
  | pop bit fit _ ih => rw [Nat.add_assoc]; exact .pop bit fit (ih q)
  | push bit _ ih => rw [Nat.add_assoc]; exact .push bit (ih q)

theorem read (a t : List Bool) (fit : (a ++ t).length ≤ cap) :
    Path cap (a ++ t) (2*a.length) t := by
  induction a with
  | nil => simpa using Path.stop fit
  | cons b a ih =>
    rw [List.cons_append,List.length_cons] at fit
    rw [List.cons_append,List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact .pop b fit (ih (by omega))

theorem write (a t : List Bool) (fit : (a ++ t).length ≤ cap) :
    Path cap t (2*a.length) (a ++ t) := by
  induction a with
  | nil => simpa using Path.stop fit
  | cons b a ih =>
    rw [List.cons_append,List.length_cons] at fit
    rw [List.cons_append,List.length_cons,Nat.mul_succ]
    exact (ih (by omega)).append (.push b (.stop fit))

variable {K R : Type} [CommRing R] [DecidableEq K]
variable {test : Rows K R → Prop} {width : ℕ} {pack : Rows K R → List Bool}

/-- An operation reads exactly its operand frames, top first, and
writes the newly collected table. The two paths meet at the same
saved suffix. The callbacks and frame conversions are separate costs. -/
inductive Replay (test : Rows K R → Prop) (pack : Rows K R → List Bool) (space : ℕ) :
    List (Op K R) → List Bool → ℕ → List Bool → Prop where
  | halt {s : List Bool} (room : s.length ≤ space) : Replay test pack space [] s 0 s
  | step {op args xs ops suffix out q}
      (reduce : fire op args = some xs) (check : test xs)
      (get : Path space (args.flatMap pack ++ suffix) (2*(args.flatMap pack).length) suffix)
      (put : Path space suffix (2*(pack (collect xs)).length) (pack (collect xs) ++ suffix))
      (next : Replay test pack space ops (pack (collect xs) ++ suffix) q out) :
      Replay test pack space (op :: ops) (args.flatMap pack ++ suffix)
        (2*(args.flatMap pack).length + 2*(pack (collect xs)).length + q) out

omit [CommRing R] [DecidableEq K] in
theorem flat_length (fixed : ∀ xs, (pack xs).length = width) (s : Stack K R) :
    (s.flatMap pack).length = s.length * width := by
  induction s with
  | nil => simp
  | cons a s ih =>
    rw [List.flatMap_cons,List.length_append,fixed,ih,List.length_cons,Nat.succ_mul]
    omega

theorem Run.initial {p : List (Op K R)} {s t : Stack K R} (h : Run test cap p s t) :
    s.length ≤ cap := by
  cases h with
  | halt fit => exact fit
  | step _ _ fit _ => exact fit

/-- Telescope the exact number of pops against pushes. The result
stack is still on the file at the end of the run. -/
theorem Run.replay {p : List (Op K R)} {s t : Stack K R}
    (h : Run test cap p s t) (fixed : ∀ xs, (pack xs).length = width) :
    ∃ q, Replay test pack (cap * width) p (s.flatMap pack) q (t.flatMap pack) ∧
      q + 2 * (t.flatMap pack).length = 4 * p.length * width + 2 * (s.flatMap pack).length := by
  induction h with
  | @halt s room =>
    exact ⟨0,.halt (by rw [flat_length fixed]; exact Nat.mul_le_mul_right _ room),by simp⟩
  | @step op args tail xs ops out reduce chk room next ih =>
    obtain ⟨q,run,bill⟩ := ih
    have fits (s : Stack K R) (hs : s.length ≤ cap) :
        (s.flatMap pack).length ≤ cap * width := by
      rw [flat_length fixed]; exact Nat.mul_le_mul_right _ hs
    have start := fits _ room
    have finish := fits _ next.initial
    rw [List.flatMap_append] at start ⊢
    simp only [List.flatMap_cons] at run finish bill
    refine ⟨_,.step reduce chk (read _ _ start) (write _ _ finish) run,?_⟩
    simp only [List.length_cons,List.length_append,fixed,Nat.mul_add,Nat.mul_one,
      Nat.add_mul] at bill ⊢
    omega

end URMChoice.Postorder

#print axioms URMChoice.Postorder.Path.bounded
#print axioms URMChoice.Postorder.read
#print axioms URMChoice.Postorder.write
#print axioms URMChoice.Postorder.Run.replay
