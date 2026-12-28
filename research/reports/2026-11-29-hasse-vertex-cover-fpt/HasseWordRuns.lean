import HasseAffineLength

/-! Count maximal runs of identical action words. A row of positive
bands has the same changes as its list of words. After the first row,
the last word is fixed, so each further row adds the same number of
changes, including the join with the preceding row. -/
namespace HasseCounting.Stack.Replay.Batch

structure WordRuns where
  first : Option ℕ
  last : Option ℕ
  count : ℕ
  deriving DecidableEq

namespace WordRuns

def start : WordRuns := ⟨none,none,0⟩

private def prefer : Option ℕ → Option ℕ → Option ℕ
  | some z, _ => some z
  | none, y => y

/-- The reference observer receives one word on every transition. -/
def one (s : WordRuns) (z : ℕ) : WordRuns :=
  ⟨prefer s.first (some z),some z,s.count + if s.last = some z then 0 else 1⟩

private theorem copies (s : WordRuns) (z n : ℕ) (pos : 0 < n) :
    (List.replicate n z).foldl one s = s.one z := by
  cases n with
  | zero => exact (Nat.lt_irrefl 0 pos).elim
  | succ n =>
    clear pos
    induction n with
    | zero => rfl
    | succ n ih =>
      change (List.replicate (n+1+1) z).foldl one s = s.one z
      rw [List.replicate_add,List.foldl_append,ih]
      change (s.one z).one z = s.one z
      obtain ⟨a,b,k⟩ := s
      cases a <;> simp [one,prefer]

theorem row (bs : Row) (i : ℕ) (s : WordRuns)
    (pos : ∀ b ∈ bs, 0 < b.1.size i) :
    (expand i bs).foldl one s = (bs.map Prod.snd).foldl one s := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    have head := pos b List.mem_cons_self
    have tail : ∀ a ∈ bs, 0 < a.1.size i :=
      fun a h => pos a (List.mem_cons_of_mem _ h)
    rw [expand,List.flatMap_cons,List.foldl_append,copies s b.2 _ head,
      List.map_cons,List.foldl_cons]
    exact ih _ tail

private theorem offset (xs : List ℕ) (s : WordRuns) (n : ℕ) :
    xs.foldl one {s with count := n + s.count} =
      {xs.foldl one s with count := n + (xs.foldl one s).count} := by
  induction xs generalizing s with
  | nil => rfl
  | cons z xs ih =>
    rw [List.foldl_cons,List.foldl_cons]
    have step : one {s with count := n+s.count} z =
        {s.one z with count := n+(s.one z).count} := by simp [one,Nat.add_assoc]
    rw [step,ih]

private def ending : List ℕ → Option ℕ
  | [] => none
  | z :: zs => prefer (ending zs) (some z)

private theorem ends (xs : List ℕ) (s : WordRuns) :
    (xs.foldl one s).first = prefer s.first xs.head? ∧
    (xs.foldl one s).last = prefer (ending xs) s.last := by
  induction xs generalizing s with
  | nil =>
    obtain ⟨a,b,k⟩ := s
    cases a <;> exact ⟨rfl,rfl⟩
  | cons z xs ih =>
    rw [List.foldl_cons,(ih (s.one z)).1,(ih (s.one z)).2]
    rw [ending]
    obtain ⟨a,b,k⟩ := s
    cases ending xs <;> cases a <;> exact ⟨rfl,rfl⟩

private def gain (xs : List ℕ) (s : WordRuns) :=
  (xs.foldl one {s with count := 0}).count

private theorem again (xs : List ℕ) (s : WordRuns) (n : ℕ) :
    let u := xs.foldl one s
    xs.foldl one {u with count := n} = {u with count := n + gain xs u} := by
  let u := xs.foldl one s
  let v := {u with count := 0}
  have a : (xs.foldl one v).first = u.first := by
    rw [(ends xs v).1]
    change prefer u.first xs.head? = u.first
    rw [show u.first = prefer s.first xs.head? from (ends xs s).1]
    cases s.first <;> cases xs.head? <;> rfl
  have b : (xs.foldl one v).last = u.last := by
    rw [(ends xs v).2]
    change prefer (ending xs) u.last = u.last
    rw [show u.last = prefer (ending xs) s.last from (ends xs s).2]
    cases ending xs <;> rfl
  have h := offset xs v n
  rw [show n + v.count = n from Nat.add_zero n] at h
  change xs.foldl one {u with count := n} = {u with count := n + gain xs u}
  rw [show ({u with count := n} : WordRuns) = {v with count := n} from rfl,h]
  change WordRuns.mk (xs.foldl one v).first (xs.foldl one v).last _ = _
  rw [a,b] <;> rfl

/-- Count the first row from the actual incoming word, then the
remaining rows from the end of that first row. -/
def rows (s : WordRuns) (xs : List ℕ) (m : ℕ) : WordRuns :=
  let u := xs.foldl one s
  if m = 0 then u else {u with count := u.count + m * gain xs u}

private theorem rows_eq (s : WordRuns) (xs : List ℕ) (m : ℕ) :
    s.rows xs m = {xs.foldl one s with
      count := (xs.foldl one s).count + m * gain xs (xs.foldl one s)} := by
  by_cases h : m = 0 <;> simp [rows,h]

theorem rows_succ (s : WordRuns) (xs : List ℕ) (m : ℕ) :
    s.rows xs (m+1) = xs.foldl one (s.rows xs m) := by
  rw [rows_eq,rows_eq,again xs s,Nat.succ_mul,Nat.add_assoc]

end WordRuns
end HasseCounting.Stack.Replay.Batch
