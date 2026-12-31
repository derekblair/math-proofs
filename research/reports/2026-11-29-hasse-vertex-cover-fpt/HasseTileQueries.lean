import HasseTileIndex

/-! Online point queries. Each gap counts the instructions to skip
after the preceding answer, or from the header for the first query.
A zero gap asks for the very next instruction. -/
namespace HasseCounting.Stack.Replay.Batch

structure Queries where
  gaps : List ℕ
  rev : List ℕ

namespace Queries

/-- Reference update, called once per literal instruction. -/
def one : Queries → ℕ → Queries
  | ⟨[],rev⟩, _ => ⟨[],rev⟩
  | ⟨0 :: gs,rev⟩, z => ⟨gs,z :: rev⟩
  | ⟨(g+1) :: gs,rev⟩, _ => ⟨g :: gs,rev⟩

private def gather (n : ℕ) (get : ℕ → Option ℕ) : ℕ → List ℕ → List ℕ → Queries
  | _, [], rev => ⟨[],rev⟩
  | i, g :: gs, rev =>
    if i+g < n then gather n get (i+g+1) gs ((get (i+g)).getD 0 :: rev)
    else ⟨(i+g-n) :: gs,rev⟩

def visit (q : Queries) (t : Tile) : Queries :=
  gather t.ticks t.wordAt 0 q.gaps q.rev

private def scan (xs : List ℕ) (i : ℕ) (gs rev : List ℕ) :=
  gather xs.length (fun j => xs[j]?) i gs rev

private theorem shift (z : ℕ) (xs : List ℕ) (i : ℕ) (gs rev : List ℕ) :
    scan (z :: xs) (i+1) gs rev = scan xs i gs rev := by
  induction gs generalizing i rev with
  | nil => rfl
  | cons g gs ih =>
    simp only [scan,gather,List.length_cons,show i+1+g = i+g+1 by omega,
      Nat.succ_lt_succ_iff,List.getElem?_cons_succ,Nat.succ_sub_succ_eq_sub]
    split
    · exact ih _ _
    · rfl

private theorem literal (xs : List ℕ) (q : Queries) :
    scan xs 0 q.gaps q.rev = xs.foldl one q := by
  induction xs generalizing q with
  | nil =>
    obtain ⟨gs,rev⟩ := q
    cases gs with
    | nil => rfl
    | cons g gs => simp [scan,gather]
  | cons z xs ih =>
    rw [List.foldl_cons,← ih]
    obtain ⟨gs,rev⟩ := q
    cases gs with
    | nil => rfl
    | cons g gs =>
      cases g with
      | zero =>
        change scan (z :: xs) 1 gs (z :: rev) = scan xs 0 gs (z :: rev)
        exact shift z xs 0 gs _
      | succ g =>
        have skip : scan (z :: xs) 0 ((g+1) :: gs) rev = scan (z :: xs) 1 (g :: gs) rev := by
          simp only [scan,gather,Nat.zero_add,Nat.add_comm 1 g]
        exact skip.trans (shift z xs 0 (g :: gs) _)

theorem visit_eq (q : Queries) (t : Tile) :
    q.visit t = t.expand.foldl one q := by
  rw [visit,← literal,scan,Tile.length,show t.wordAt = fun j => t.expand[j]? from
    funext t.wordAt_eq]

theorem fold_eq (q : Queries) (ts : List Tile) :
    ts.foldl visit q = (ts.flatMap Tile.expand).foldl one q := by
  induction ts generalizing q with
  | nil => rfl
  | cons t ts ih => rw [List.foldl_cons,visit_eq,ih,List.flatMap_cons,List.foldl_append]

theorem single_eq (xs : List ℕ) (j : ℕ) :
    (xs.foldl one ⟨[j],[]⟩).rev.head? = xs[j]? := by
  rw [← literal]
  change (scan xs 0 [j] []).rev.head? = _
  rw [scan,gather,Nat.zero_add]
  by_cases h : j < xs.length
  · rw [ite_eq_left h,List.getElem?_eq_getElem h]; rfl
  · rw [ite_eq_right h,List.getElem?_eq_none (not_lt.mp h)]; rfl

/-- Requesting every position through the end leaves all later
requests unanswered, even when the last word is a failed read. -/
theorem dense_eq (xs gs rev : List ℕ) :
    xs.foldl one ⟨List.replicate xs.length 0 ++ gs,rev⟩ = ⟨gs,xs.reverse ++ rev⟩ := by
  induction xs generalizing rev with
  | nil => rfl
  | cons z xs ih =>
    rw [List.length_cons,List.replicate_succ,List.cons_append,List.foldl_cons,one,
      ih,List.reverse_cons,List.append_assoc,List.singleton_append]

end Queries
end HasseCounting.Stack.Replay.Batch
