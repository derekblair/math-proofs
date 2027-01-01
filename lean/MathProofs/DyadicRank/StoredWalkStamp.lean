import MathProofs.DyadicRank.StoredWalkRows

/-! The traversal of a linked row presents its targets in reverse file
order. The stamp vector and the target array survive row changes.
Count two node reads and a stamp read per hit, plus a stamp write and
one array write on the first encounter of a target. -/
namespace DyadicRank.StoredWalk.Stamp
variable {n : Nat}

structure State (n : Nat) where
  tags : Vector Nat n
  data : Array (Fin n)
  starts : Array Nat
  reads : Nat
  writes : Nat

def visit (x : Fin n) (s : State n) (y : Fin n) :=
  if s.tags[y.val] = x.val + 1 then
    { s with reads := s.reads + 3 }
  else
    { s with tags := s.tags.set y.val (x.val + 1)
             data := s.data.push y
             reads := s.reads + 3
             writes := s.writes + 2 }

def sweep (x : Fin n) (s : State n) (ys : List (Fin n)) :=
  ys.reverse.foldl (visit x) s

theorem sweep_cons (x : Fin n) (s : State n) (y : Fin n) (ys : List (Fin n)) :
    sweep x s (y :: ys) = visit x (sweep x s ys) y := by
  simp [sweep, List.foldl_append]

theorem stamp_read (x : Fin n) (s : State n) (ys : List (Fin n)) (z : Fin n) :
    (sweep x s ys).tags[z.val] = if z ∈ ys then x.val + 1 else s.tags[z.val] := by
  induction ys with
  | nil => simp [sweep]
  | cons y ys ih =>
    rw [sweep_cons, visit]
    by_cases h : y = z
    · subst z
      split
      · rename_i he
        simp only [List.mem_cons_self, ↓reduceIte, he]
      · simp
    · have hn : y.val ≠ z.val := fun e => h (Fin.ext e)
      split <;> simp [Ne.symm h, hn, ih]

def fresh (s : State n) (x : Fin n) := ∀ y : Fin n, s.tags[y.val] ≠ x.val + 1

theorem preserve (x z : Fin n) (s : State n) (ys : List (Fin n))
    (h : x ≠ z) (hz : fresh s z) : fresh (sweep x s ys) z := by
  intro y
  rw [stamp_read]
  split
  · exact fun e => h (Fin.ext (Nat.succ.inj e))
  · exact hz y

theorem sweep_spec (x : Fin n) (s : State n) (ys : List (Fin n)) (h : fresh s x) :
    let t := sweep x s ys
    t.data.toList = s.data.toList ++ (unique ys).reverse ∧ t.starts = s.starts ∧
      t.reads = s.reads + 3 * ys.length ∧ t.writes = s.writes + 2 * (unique ys).length := by
  induction ys with
  | nil => simp [sweep, unique]
  | cons y ys ih =>
    obtain ⟨hd, hb, hr, hw⟩ := ih
    rw [sweep_cons, visit, stamp_read, unique]
    by_cases hy : y ∈ ys
    · simp [hy, hd, hb, hr, hw, Nat.mul_succ, Nat.add_assoc]
    · simp [hy, h y, hd, hb, hr, hw, Nat.mul_succ, Nat.add_assoc]

end DyadicRank.StoredWalk.Stamp
