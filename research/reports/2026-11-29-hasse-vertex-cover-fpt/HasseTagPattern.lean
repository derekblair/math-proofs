import HasseAffineLength

/-! Recognize a repeated sequence of tags without expanding a row.
Two adjacent bands of the same tag may have opposite slopes. Their
sum determines the length of the combined run. -/
namespace HasseCounting.Stack.Replay.Batch.TagPattern

/-- Pairs give the number of instructions followed by their tag. -/
abbrev Line := List (ℕ × ℕ)

def letters (r : Line) := r.flatMap fun b => List.replicate b.1 b.2

def copies (n : ℕ) (r : Line) := (List.replicate n (letters r)).flatten

theorem copies_add (m n : ℕ) (r : Line) :
    copies (m+n) r = copies m r ++ copies n r := by
  rw [copies,List.replicate_add,List.flatten_append] <;> rfl

theorem copies_succ (n : ℕ) (r : Line) :
    copies (n+1) r = letters r ++ copies n r := by
  rw [copies,List.replicate_succ,List.flatten_cons] <;> rfl

private def joinBand (m : ℕ) (b : Band) : Row → Row
  | [] => [b]
  | c :: cs =>
    if b.2 = c.2 ∧ b.1.positive m = true ∧ c.1.positive m = true then
      (b.1.add c.1,b.2) :: cs
    else b :: c :: cs

private theorem join_eq (m i : ℕ) (le : i ≤ m) (b : Band) (bs : Row) :
    expand i (joinBand m b bs) = List.replicate (b.1.size i) b.2 ++ expand i bs := by
  cases bs with
  | nil => rfl
  | cons c cs =>
    rw [joinBand]
    split
    · rename_i h
      have size := Span.add_size (Span.pos h.2.1 le).le (Span.pos h.2.2 le).le
      simp only [expand,List.flatMap_cons,size,h.1,List.replicate_add,List.append_assoc]
    · rfl

def coalesce (m : ℕ) (bs : Row) := bs.foldr (joinBand m) []

theorem coalesce_eq (m i : ℕ) (le : i ≤ m) (bs : Row) :
    expand i (coalesce m bs) = expand i bs := by
  unfold coalesce
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.foldr_cons,join_eq m i le,ih] <;> rfl

private def line (bs : Row) : Line := bs.map fun b => (b.1.size 0,b.2)

private theorem flat_row (bs : Row) (i : ℕ) (ok : bs.all (fun b => b.1.slope == 0) = true) :
    expand i bs = letters (line bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    have zero : b.1.slope = 0 := beq_iff_eq.mp ok.1
    have size : b.1.size i = b.1.size 0 := by simp [Span.size,Span.val,zero]
    change List.replicate (b.1.size i) b.2 ++ expand i bs =
      List.replicate (b.1.size 0) b.2 ++ letters (line bs)
    rw [size,ih ok.2]

/-- A successful test gives one fixed template for all rows. -/
def template (t : Tile) : Option Line :=
  let bs := coalesce (t.count-1) t.runs
  if bs.all (fun b => b.1.slope == 0) then some (line bs) else none

theorem template_eq (t : Tile) {r : Line} (ok : template t = some r) :
    t.expand = copies t.count r := by
  simp only [template] at ok
  split at ok
  · rename_i flat
    cases ok
    let bs := coalesce (t.count-1) t.runs
    have row (i : ℕ) (lt : i < t.count) : expand i t.runs = letters (line bs) := by
      rw [← coalesce_eq (t.count-1) i (by omega)]
      exact flat_row bs i flat
    have rows (js : List ℕ) (h : ∀ i ∈ js, i < t.count) :
        (js.flatMap fun i => expand i t.runs) = copies js.length (line bs) := by
      induction js with
      | nil => rfl
      | cons i js ih =>
        rw [List.flatMap_cons,row i (h i List.mem_cons_self),
          ih (fun j hj => h j (List.mem_cons_of_mem _ hj)),List.length_cons,copies_succ]
    have all := rows (List.range t.count) (fun _ hi => List.mem_range.mp hi)
    rw [List.length_range] at all
    exact all
  · contradiction

/-- A one-tag tile needs only its total length, even when the row
length itself varies. This handles the intervening unary loops. -/
theorem uniform_eq (t : Tile) (z : ℕ) (ok : t.runs.all (fun b => b.2 == z) = true) :
    t.expand = List.replicate t.ticks z := by
  have row (i : ℕ) (bs : Row) (h : bs.all (fun b => b.2 == z) = true) :
      expand i bs = List.replicate (expand i bs).length z := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      rw [List.all_cons,Bool.and_eq_true] at h
      have same : b.2 = z := beq_iff_eq.mp h.1
      change List.replicate (b.1.size i) b.2 ++ expand i bs =
        List.replicate (List.replicate (b.1.size i) b.2 ++ expand i bs).length z
      rw [List.length_append,List.length_replicate,List.replicate_add,same]
      exact congrArg (List.replicate (b.1.size i) z ++ ·) (ih h.2)
  rw [← Tile.length]
  unfold Tile.expand
  induction (List.range t.count) with
  | nil => rfl
  | cons i js ih =>
    rw [List.flatMap_cons,List.length_append,List.replicate_add]
    exact congrArg₂ List.append (row i t.runs ok) ih

end HasseCounting.Stack.Replay.Batch.TagPattern
