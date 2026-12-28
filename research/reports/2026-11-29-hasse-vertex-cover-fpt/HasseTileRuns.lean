import HasseWordRuns

/-! The fast case needs only endpoint tests. Retain literal semantics
on arbitrary supplied tiles, including bands clipped at zero. -/
namespace HasseCounting.Stack.Replay.Batch.WordRuns

private theorem positive_rows (bs : Row) (s : WordRuns) (m : ℕ)
    (pos : ∀ i ≤ m, ∀ b ∈ bs, 0 < b.1.size i) :
    (Tile.mk bs (m+1)).expand.foldl one s = s.rows (bs.map Prod.snd) m := by
  induction m with
  | zero =>
    change (expand 0 bs ++ []).foldl one s = _
    rw [List.append_nil,row bs 0 s (pos 0 le_rfl)]
    simp [rows]
  | succ m ih =>
    have prev := ih (fun i le => pos i (Nat.le_succ_of_le le))
    have split : (Tile.mk bs (m+1+1)).expand =
        (Tile.mk bs (m+1)).expand ++ expand (m+1) bs := by
      simp only [Tile.expand,List.range_succ (m+1),List.flatMap_append,List.flatMap_singleton]
    rw [split,List.foldl_append,prev,row bs (m+1) _ (pos _ le_rfl),rows_succ]

def visit (s : WordRuns) (t : Tile) : WordRuns :=
  match t.count with
  | 0 => s
  | m+1 =>
    if t.runs.all (fun b => b.1.positive m) then s.rows (t.runs.map Prod.snd) m
    else t.expand.foldl one s

theorem visit_eq (s : WordRuns) (t : Tile) :
    s.visit t = t.expand.foldl one s := by
  obtain ⟨bs,_ | m⟩ := t
  · rfl
  · simp only [visit]
    split
    · rename_i ok
      refine (positive_rows bs s m ?_).symm
      intro i le b mem
      have positive := Span.pos (List.all_eq_true.mp ok b mem) le
      unfold Span.size
      omega
    · rfl

theorem fold_eq (s : WordRuns) (ts : List Tile) :
    ts.foldl visit s = (ts.flatMap Tile.expand).foldl one s := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    rw [List.foldl_cons,visit_eq,ih,List.flatMap_cons,List.foldl_append]

end HasseCounting.Stack.Replay.Batch.WordRuns
