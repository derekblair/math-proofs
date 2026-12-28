import HasseRowSelect
import HasseTileIndex

/-! Search by the area of matching bands. Once a row is found,
add the area of *all* earlier rows to recover the absolute position.
The search permits missing tags, empty bands and arbitrarily many
empty rows between two hits. -/
namespace HasseCounting.Stack.Replay.Batch
namespace Tile

def kept (t : Tile) (z : ℕ) : Tile :=
  ⟨t.runs.filter (fun b => b.2 == z),t.count⟩

theorem kept_ticks (t : Tile) (z base : ℕ) :
    (occurrences z base t.expand).length = (t.kept z).ticks := by
  rw [occurrences_length,Tally.select_tile,Tile.length] <;> rfl

def eventAt (t : Tile) (z base j : ℕ) : Option (ℕ × ℕ) :=
  let u := t.kept z
  if j < u.ticks then
    let i := u.rowIndex j
    selectRow z i t.runs (base + before t.runs i) (j - before u.runs i)
  else none

private theorem prefix_event (bs : Row) (z base n k j : ℕ)
    (lt : j < ((Tile.mk bs n).kept z).ticks) :
    (occurrences z base (Tile.mk bs (n+k)).expand)[j]? =
      (occurrences z base (Tile.mk bs n).expand)[j]? := by
  rw [← kept_ticks _ _ base] at lt
  simp only [Tile.expand] at lt ⊢
  rw [List.range_add,List.flatMap_append,occurrences_append,List.getElem?_append_left lt]

theorem eventAt_eq (t : Tile) (z base j : ℕ) :
    t.eventAt z base j = (occurrences z base t.expand)[j]? := by
  obtain ⟨bs,n⟩ := t
  let u := (Tile.mk bs n).kept z
  simp only [eventAt]
  by_cases hit : j < u.ticks
  · rw [ite_eq_left hit]
    let i := u.rowIndex j
    obtain ⟨lt,left,right⟩ := u.rowIndex_bounds j hit
    have pre := prefix_event bs z base (i+1) (n-(i+1)) j right
    rw [Nat.add_sub_of_le (show i+1 ≤ n from lt)] at pre
    have step : (Tile.mk bs (i+1)).expand =
        (Tile.mk bs i).expand ++ Batch.expand i bs := by
      simp only [Tile.expand]
      rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
    have past : (occurrences z base (Tile.mk bs i).expand).length ≤ j := by
      rw [kept_ticks]; exact left
    rw [pre,step,occurrences_append,List.getElem?_append_right past,kept_ticks,Tile.length]
    exact selectRow_eq z i bs (base + before bs i) (j - before u.runs i)
  · rw [ite_eq_right hit,List.getElem?_eq_none (by rw [kept_ticks]; exact not_lt.mp hit)]

end Tile

def selectEvent (z : ℕ) : List Tile → ℕ → ℕ → Option (ℕ × ℕ)
  | [], _, _ => none
  | t :: ts, base, j =>
    let n := (t.kept z).ticks
    if j < n then t.eventAt z base j
    else selectEvent z ts (base+t.ticks) (j-n)

theorem selectEvent_eq (z : ℕ) (ts : List Tile) (base j : ℕ) :
    selectEvent z ts base j = (occurrences z base (ts.flatMap Tile.expand))[j]? := by
  induction ts generalizing base j with
  | nil => rfl
  | cons t ts ih =>
    simp only [selectEvent,List.flatMap_cons,occurrences_append]
    by_cases hit : j < (t.kept z).ticks
    · have fits : j < (occurrences z base t.expand).length := by rw [Tile.kept_ticks]; exact hit
      rw [ite_eq_left hit,Tile.eventAt_eq,List.getElem?_append_left fits]
    · have past : (occurrences z base t.expand).length ≤ j := by
        rw [Tile.kept_ticks]; exact not_lt.mp hit
      rw [ite_eq_right hit,ih,List.getElem?_append_right past,Tile.kept_ticks,Tile.length]

end HasseCounting.Stack.Replay.Batch

namespace HasseCounting.Stack.Replay.Batch

/-- A streaming search needs only the next absolute offset and
the number of matching instructions still to skip. -/
inductive Picker
  | waiting (base skip : ℕ)
  | done (answer : Option (ℕ × ℕ))

namespace Picker

def result : Picker → Option (ℕ × ℕ)
  | .waiting _ _ => none
  | .done r => r

def visit (z : ℕ) : Picker → Tile → Picker
  | .done r, _ => .done r
  | .waiting base j, t =>
    let m := (t.kept z).ticks
    if j < m then .done (t.eventAt z base j) else .waiting (base+t.ticks) (j-m)

private theorem locked (z : ℕ) (ts : List Tile) (r : Option (ℕ × ℕ)) :
    ts.foldl (visit z) (.done r) = .done r := by
  induction ts with
  | nil => rfl
  | cons t ts ih => exact ih

theorem fold_eq (z : ℕ) (ts : List Tile) (base j : ℕ) :
    (ts.foldl (visit z) (.waiting base j)).result =
      (occurrences z base (ts.flatMap Tile.expand))[j]? := by
  rw [← selectEvent_eq]
  induction ts generalizing base j with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.foldl_cons,visit,selectEvent]
    by_cases hit : j < (t.kept z).ticks
    · rw [ite_eq_left hit,ite_eq_left hit,locked] <;> rfl
    · rw [ite_eq_right hit,ite_eq_right hit,ih]

end Picker
end HasseCounting.Stack.Replay.Batch
