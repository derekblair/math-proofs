import HasseTagPattern

/-! Check an ordered sequence of repeated rows. A tile can supply a
prefix of a single run or several complete rows. The checker rejects
unsupported alignments. Every successful comparison is exact. -/
namespace HasseCounting.Stack.Replay.Batch.TagPattern

abbrev Script := List (ℕ × Line)

def decode (p : Script) := p.flatMap fun x => copies x.1 x.2

theorem decode_cons (k : ℕ) (r : Line) (p : Script) :
    decode ((k,r) :: p) = copies k r ++ decode p := by
  rfl

def rows (n : ℕ) (r : Line) (p : Script) : Script :=
  if n = 0 then p else (n,r) :: p

theorem decode_rows (n : ℕ) (r : Line) (p : Script) :
    decode (rows n r p) = copies n r ++ decode p := by
  unfold rows
  split
  · rename_i h
    subst n
    rfl
  · rfl

private def once (r : Line) (p : Script) : Script :=
  if r.isEmpty then p else (1,r) :: p

private theorem decode_once (r : Line) (p : Script) :
    decode (once r p) = letters r ++ decode p := by
  cases r with
  | nil => rfl
  | cons b bs =>
    change decode ((0+1,b :: bs) :: p) = _
    rw [decode_cons,copies_succ,show copies 0 (b :: bs) = [] from rfl,List.append_nil]

private def rest (n z : ℕ) (r : Line) : Line :=
  if n = 0 then r else (n,z) :: r

private theorem rest_eq (n z : ℕ) (r : Line) :
    letters (rest n z r) = List.replicate n z ++ letters r := by
  unfold rest
  split
  · rename_i h
    subst n
    rfl
  · rfl

/-- Leave the unused suffix of the current row ahead of the
remaining copies. Never silently cross a boundary. -/
def chunk (n z : ℕ) : Script → Option Script
  | (k+1,(m,y) :: r) :: p =>
    if z = y ∧ n ≤ m then some (once (rest (m-n) y r) (rows k ((m,y) :: r) p))
    else none
  | _ => none

theorem chunk_eq {p q : Script} {n z : ℕ} (ok : chunk n z p = some q) :
    decode p = List.replicate n z ++ decode q := by
  rcases p with _ | ⟨⟨k,r⟩,p⟩
  · contradiction
  cases k with
  | zero => contradiction
  | succ k =>
    rcases r with _ | ⟨⟨m,y⟩,r⟩
    · contradiction
    rw [chunk] at ok
    split at ok
    · rename_i h
      cases ok
      rw [decode_cons,copies_succ,decode_once,rest_eq,decode_rows,h.1,
        show letters ((m,y) :: r) = List.replicate m y ++ letters r from rfl]
      simp only [List.append_assoc]
      rw [← List.append_assoc (List.replicate n y),← List.replicate_add,Nat.add_sub_of_le h.2]
    · contradiction

def whole (n : ℕ) (r : Line) : Script → Option Script
  | [] => none
  | (k,s) :: p => if r = s ∧ n ≤ k then some (rows (k-n) s p) else none

theorem whole_eq {p q : Script} {n : ℕ} {r : Line} (ok : whole n r p = some q) :
    decode p = copies n r ++ decode q := by
  rcases p with _ | ⟨⟨k,s⟩,p⟩
  · contradiction
  rw [whole] at ok
  split at ok
  · rename_i h
    cases ok
    rw [decode_cons,decode_rows,h.1,← List.append_assoc,← copies_add,Nat.add_sub_of_le h.2]
  · contradiction

def compareTile (p : Script) (t : Tile) : Option Script :=
  let z := (t.runs.head?.map Prod.snd).getD 0
  if t.runs.all (fun b => b.2 == z) then chunk t.ticks z p
  else (template t).bind fun r => whole t.count r p

theorem compare_eq {p q : Script} {t : Tile} (ok : compareTile p t = some q) :
    decode p = t.expand ++ decode q := by
  simp only [compareTile] at ok
  split at ok
  · rename_i uniform
    rw [uniform_eq t _ uniform]
    exact chunk_eq ok
  · cases h : template t with
    | none => rw [h] at ok; contradiction
    | some r =>
      rw [h] at ok
      rw [template_eq t h]
      exact whole_eq (p := p) (n := t.count) (r := r) ok

def visit (s : Option Script) (t : Tile) := s.bind fun p => compareTile p t

/-- From any initial cursor, an exact prefix and the unconsumed
suffix. A failed comparison can never turn into acceptance. -/
theorem visit_eq {ts : List Tile} {s : Option Script} {q : Script}
    (ok : ts.foldl visit s = some q) :
    ∃ p, s = some p ∧ decode p = ts.flatMap Tile.expand ++ decode q := by
  induction ts generalizing s with
  | nil => exact ⟨q,ok,rfl⟩
  | cons t ts ih =>
    rw [List.foldl_cons] at ok
    obtain ⟨u,next,tail⟩ := ih ok
    cases s with
    | none => contradiction
    | some p =>
      refine ⟨p,rfl,?_⟩
      have first : compareTile p t = some u := next
      rw [compare_eq first,tail,List.flatMap_cons,List.append_assoc]

theorem exact_match {ts : List Tile} {p : Script}
    (ok : ts.foldl visit (some p) = some []) :
    decode p = ts.flatMap Tile.expand := by
  obtain ⟨_,eq,out⟩ := visit_eq ok
  rw [Option.some.inj eq,out,show decode [] = [] from rfl,List.append_nil]

end HasseCounting.Stack.Replay.Batch.TagPattern
