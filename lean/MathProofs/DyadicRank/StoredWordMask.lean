import MathProofs.DyadicRank.StoredWordPanel

/-! A directory includes a slot even for an empty support row.
The presence of a slot therefore tests membership in the source
shore. Filtering a complete list needs just one path per entry. -/
noncomputable section
namespace DyadicRank.StoredStream
open Route (Input Row Panel fetch fill panel)
variable {n : ℕ}

theorem present (N : Input n) (t : Row n) (xs : List (Fin n)) (x : Fin n) :
    (fetch (fill N t xs).1 x).1.isSome = decide (x ∈ xs) := by
  induction xs with
  | nil => simp [fill]
  | cons y ys ih =>
    by_cases he : x = y
    · simp [fill,he]
    · simp [fill,he,ih]

def select (P : Panel n) : List (Fin n) → List (Fin n) × ℕ
  | [] => ([],0)
  | x::xs =>
    let h := fetch P x
    let r := select P xs
    (if h.1.isSome then x::r.1 else r.1,h.2+r.2)

theorem select_eq (N : Input n) (xs ys l : List (Fin n)) :
    (select (panel N xs ys).1 l).1 = StoredBuild.screen l xs.toFinset := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have he : (fetch (panel N xs ys).1 x).1.isSome = decide (x ∈ xs.toFinset) := by
      simpa only [panel,List.mem_toFinset] using present N (Route.mask ys) xs x
    unfold StoredBuild.screen at *
    simp only [select,he,ih,List.filter_cons]

theorem select_cost (P : Panel n) (l : List (Fin n)) :
    (select P l).2 = l.length * (width n+1) := by
  induction l with
  | nil => exact (Nat.zero_mul _).symm
  | cons x l ih =>
    simp only [select,Route.fetch_cost,ih,List.length_cons,Nat.succ_mul]
    exact Nat.add_comm _ _

end DyadicRank.StoredStream
