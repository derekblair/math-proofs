import HasseTileRuns

/-! A live action tally. Each accepted band updates one bucket, regardless
of its number of columns or rows. A lookup agrees with filtering the
literal action stream, including words which never occur. -/
namespace HasseCounting.Stack.Replay.Batch

structure Tally where
  steps : ℕ
  bins : Std.HashMap ℕ ℕ
  runs : WordRuns

namespace Tally

def start : Tally := ⟨0,{},WordRuns.start⟩

def hits (h : Tally) (z : ℕ) := h.bins[z]?.getD 0

def add (h : Tally) (z n : ℕ) : Tally :=
  ⟨h.steps+n,h.bins.alter z (fun a => some (a.getD 0 + n)),h.runs⟩

theorem hits_add (h : Tally) (z v n : ℕ) :
    (h.add v n).hits z = h.hits z + if v = z then n else 0 := by
  by_cases e : v = z
  · subst v
    simp [hits,add]
  · unfold hits add
    rw [Std.HashMap.getElem?_alter]
    simp [e]

def visit (h : Tally) (t : Tile) : Tally :=
  let totals := match t.count with
    | 0 => h
    | n+1 => t.runs.foldl (fun (a : Tally) (b : Band) => a.add b.2 (area b.1 n)) h
  {totals with runs := h.runs.visit t}

theorem runs_fold (h : Tally) (xs : List Tile) :
    (xs.foldl visit h).runs = (xs.flatMap Tile.expand).foldl WordRuns.one h.runs := by
  induction xs generalizing h with
  | nil => rfl
  | cons t ts ih =>
    rw [List.foldl_cons,ih,List.flatMap_cons,List.foldl_append,← WordRuns.visit_eq]
    rfl

private theorem keep (z v n : ℕ) :
    (List.replicate n v).filter (· == z) =
      if v = z then List.replicate n v else [] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.filter_cons,ih]
    by_cases e : v = z <;> simp [e]

private theorem select_row (z i : ℕ) (bs : Row) :
    (expand i bs).filter (· == z) = expand i (bs.filter fun b => b.2 == z) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    unfold expand at ih ⊢
    rw [List.flatMap_cons,List.filter_append,keep,ih,List.filter_cons]
    by_cases e : b.2 = z <;> simp [e]

theorem select_tile (z : ℕ) (t : Tile) :
    t.expand.filter (· == z) = (Tile.mk (t.runs.filter fun b => b.2 == z) t.count).expand := by
  change ((List.range t.count).flatMap (fun i => expand i t.runs)).filter (· == z) =
    (List.range t.count).flatMap (fun i => expand i (t.runs.filter fun b => b.2 == z))
  induction (List.range t.count) with
  | nil => rfl
  | cons i js ih =>
    rw [List.flatMap_cons,List.filter_append,select_row,ih,List.flatMap_cons]

theorem visit_spec (h : Tally) (t : Tile) (z : ℕ) :
    (h.visit t).steps = h.steps + t.expand.length ∧
    (h.visit t).hits z = h.hits z + (t.expand.filter (· == z)).length := by
  rw [select_tile,Tile.length,Tile.length]
  obtain ⟨bs,_ | n⟩ := t
  · exact ⟨rfl,rfl⟩
  change ((bs.foldl (fun (a : Tally) b => a.add b.2 (area b.1 n)) h).steps =
      h.steps + (bs.map fun b => area b.1 n).sum) ∧
    (bs.foldl (fun (a : Tally) b => a.add b.2 (area b.1 n)) h).hits z =
      h.hits z + ((bs.filter fun b => b.2 == z).map fun b => area b.1 n).sum
  induction bs generalizing h with
  | nil => exact ⟨rfl,rfl⟩
  | cons b bs ih =>
    have next := ih (h.add b.2 (area b.1 n))
    rw [List.foldl_cons,next.1,next.2,hits_add]
    rw [List.filter_cons]
    by_cases e : b.2 = z <;> simp [e,add,Nat.add_assoc]

theorem fold_spec (h : Tally) (xs : List Tile) (z : ℕ) :
    (xs.foldl visit h).steps = h.steps + (xs.flatMap Tile.expand).length ∧
    (xs.foldl visit h).hits z =
      h.hits z + ((xs.flatMap Tile.expand).filter (· == z)).length := by
  induction xs generalizing h with
  | nil => exact ⟨rfl,rfl⟩
  | cons t xs ih =>
    have next := ih (h.visit t)
    have first := visit_spec h t z
    constructor
    · rw [List.foldl_cons,next.1,first.1,List.flatMap_cons,List.length_append,Nat.add_assoc]
    · rw [List.foldl_cons,next.2,first.2,List.flatMap_cons,List.filter_append,List.length_append,
        Nat.add_assoc]

end Tally
end HasseCounting.Stack.Replay.Batch
