import HasseWordReplay

/-! Consume compressed words one transition at a time. The three
loops use counters for the row and column indices and traverse the
stored bands in order. No list of rows or copies is allocated. -/
namespace HasseCounting.Stack.Replay.Batch
variable {K L : Type} [DecidableEq K]

abbrev ReaderState (K L : Type) := Option (State K L Tally)

namespace ReaderState
variable (P : Program K L)

def feed : ReaderState K L → List ℕ → ReaderState K L
  | none, _ => none
  | some s, zs => supply P zs s

private theorem feed_nil (s : ReaderState K L) : feed P s [] = s := by cases s <;> rfl

private theorem feed_cons (s : ReaderState K L) (z : ℕ) (zs : List ℕ) :
    feed P s (z :: zs) = feed P (feed P s [z]) zs := by
  rcases s with _ | ⟨pc,v,a⟩
  · rfl
  cases pc with
  | none => rfl
  | some l =>
    simp only [feed,supply]
    cases reissue P l v z <;> rfl

theorem feed_append (s : ReaderState K L) (xs ys : List ℕ) :
    feed P s (xs ++ ys) = feed P (feed P s xs) ys := by
  induction xs generalizing s with
  | nil => rw [List.nil_append,feed_nil]
  | cons z xs ih =>
    rw [List.cons_append,feed_cons,ih,feed_cons P s z xs]

private def copies (z : ℕ) : ℕ → ReaderState K L → ReaderState K L
  | 0, s => s
  | _+1, none => none
  | n+1, some s => copies z n (supply P [z] s)

private theorem copies_eq (z n : ℕ) (s : ReaderState K L) :
    copies P z n s = feed P s (List.replicate n z) := by
  induction n generalizing s with
  | zero => rw [copies,List.replicate_zero,feed_nil]
  | succ n ih =>
    cases s with
    | none => rfl
    | some s =>
      rw [copies,ih,List.replicate_succ,feed_cons] <;> rfl

private def row (i : ℕ) (s : ReaderState K L) (bs : Row) :=
  bs.foldl (fun a b => copies P b.2 (b.1.size i) a) s

private theorem row_eq (i : ℕ) (s : ReaderState K L) (bs : Row) :
    row P i s bs = feed P s (expand i bs) := by
  induction bs generalizing s with
  | nil => exact (feed_nil P s).symm
  | cons b bs ih =>
    change row P i (copies P b.2 (b.1.size i) s) bs = _
    rw [ih,copies_eq]
    unfold expand
    rw [List.flatMap_cons,feed_append]

private def rows (bs : Row) : ℕ → ℕ → ReaderState K L → ReaderState K L
  | 0, _, s => s
  | _+1, _, none => none
  | n+1, i, some s => rows bs n (i+1) (row P i (some s) bs)

private theorem rows_eq (bs : Row) (n i : ℕ) (s : ReaderState K L) :
    rows P bs n i s = feed P s ((List.range' i n).flatMap fun j => expand j bs) := by
  induction n generalizing i s with
  | zero => rw [rows,List.range'_zero,List.flatMap_nil,feed_nil]
  | succ n ih =>
    cases s with
    | none => rfl
    | some s =>
      rw [rows,ih,row_eq,List.range'_succ,List.flatMap_cons,feed_append]

def visit (s : ReaderState K L) (t : Tile) := rows P t.runs t.count 0 s

theorem visit_eq (s : ReaderState K L) (t : Tile) :
    visit P s t = feed P s t.expand := by
  rw [visit,rows_eq,Tile.expand,List.range_eq_range']

theorem fold_eq (s : ReaderState K L) (ts : List Tile) :
    ts.foldl (visit P) s = feed P s (ts.flatMap Tile.expand) := by
  induction ts generalizing s with
  | nil => exact (feed_nil P s).symm
  | cons t ts ih =>
    rw [List.foldl_cons,ih,visit_eq,List.flatMap_cons,feed_append]

end ReaderState
end HasseCounting.Stack.Replay.Batch
