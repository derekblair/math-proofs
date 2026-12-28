import HasseTileView
import HasseTileIndex

/-! Use areas for the vertical search and band sizes for the horizontal
search. Looking up one edge never constructs a list of earlier edges. -/
namespace HasseCounting.Stack.Replay.Batch

variable {K L : Type} [DecidableEq K] (P : Program K L)

/-- The bisection asks about prefixes, not just the whole tile. Every
nonempty prefix of an accepted family uses the closed area formula. -/
theorem Tile.Solid.before_eq {t : Tile} (ok : t.Solid) (i : ℕ) (lt : i < t.count) :
    Tile.before t.runs (i+1) =
      (t.runs.map fun b => (i+1)*(b.1.size 0 + b.1.size i)/2).sum := by
  change (t.runs.map fun b => area b.1 i).sum = _
  refine congrArg List.sum (List.map_congr_left fun b mem => ?_)
  unfold Tile.Solid at ok
  have good := List.all_eq_true.mp ok b mem
  have last := Span.pos good (show i ≤ t.count-1 by omega)
  simp only [Span.positive,decide_eq_true_eq] at good
  rw [area,ite_eq_left ⟨good.1.le,last.le⟩]

def rowShot (i : ℕ) : List (BandView K L) → ℕ → Option (Shot K L)
  | [], _ => none
  | x :: xs, j =>
    if j < x.band.1.size i then some (x.shot P i j)
    else rowShot i xs (j-x.band.1.size i)

theorem rowShot_eq (i : ℕ) (xs : List (BandView K L)) (j : ℕ) :
    (rowShot P i xs j).map Shot.edge = (rowEdges P xs i)[j]? := by
  induction xs generalizing j with
  | nil => rfl
  | cons x xs ih =>
    have len : (x.edges P i).length = x.band.1.size i := by
      rw [BandView.edges,List.length_map,List.length_range]
    change _ = (x.edges P i ++ rowEdges P xs i)[j]?
    rw [rowShot]
    by_cases hit : j < x.band.1.size i
    · have fits : j < (x.edges P i).length := by rw [len]; exact hit
      have col : j < (List.range (x.band.1.size i)).length := by rw [List.length_range]; exact hit
      rw [ite_eq_left hit,List.getElem?_append_left fits,BandView.edges,List.getElem?_map,
        List.getElem?_eq_getElem col,List.getElem_range] <;> rfl
    · have past : (x.edges P i).length ≤ j := by rw [len]; exact not_lt.mp hit
      rw [ite_eq_right hit,List.getElem?_append_right past,len,ih]

private theorem row_length (xs : List (BandView K L)) (i : ℕ) :
    (rowEdges P xs i).length = (expand i (xs.map BandView.band)).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (x.edges P i ++ rowEdges P xs i).length =
      (List.replicate (x.band.1.size i) x.band.2 ++ expand i (xs.map BandView.band)).length
    rw [List.length_append,List.length_append,ih,BandView.edges,List.length_map,
      List.length_range,List.length_replicate]

theorem TileView.length (x : TileView K L) : (x.edges P).length = x.tile.ticks := by
  obtain ⟨xs,n⟩ := x
  rw [← Tile.length]
  change ((List.range n).flatMap (rowEdges P xs)).length =
    ((List.range n).flatMap fun i => expand i (xs.map BandView.band)).length
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.range_succ,List.flatMap_append,List.flatMap_singleton,
      List.length_append,ih,row_length]

def TileView.lookup (x : TileView K L) (j : ℕ) : Option (Shot K L) :=
  let t := x.tile
  if j < t.ticks then
    let i := t.rowIndex j
    rowShot P i x.bands (j-Tile.before t.runs i)
  else none

private theorem prefix_edge (xs : List (BandView K L)) (n k j : ℕ)
    (lt : j < Tile.before (xs.map BandView.band) n) :
    ((TileView.mk xs (n+k)).edges P)[j]? = ((TileView.mk xs n).edges P)[j]? := by
  have fits : j < ((TileView.mk xs n).edges P).length := by rw [TileView.length]; exact lt
  simp only [TileView.edges] at fits ⊢
  rw [List.range_add,List.flatMap_append,List.getElem?_append_left fits]

theorem TileView.lookup_eq (x : TileView K L) (j : ℕ) :
    (x.lookup P j).map Shot.edge = (x.edges P)[j]? := by
  obtain ⟨xs,n⟩ := x
  let t := (TileView.mk xs n).tile
  simp only [TileView.lookup]
  by_cases hit : j < t.ticks
  · rw [ite_eq_left hit]
    let i := t.rowIndex j
    obtain ⟨lt,left,right⟩ := t.rowIndex_bounds j hit
    have pre := prefix_edge P xs (i+1) (n-(i+1)) j right
    rw [Nat.add_sub_of_le (show i+1 ≤ n from lt)] at pre
    have step : (TileView.mk xs (i+1)).edges P =
        (TileView.mk xs i).edges P ++ rowEdges P xs i := by
      simp only [TileView.edges]
      rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
    have past : ((TileView.mk xs i).edges P).length ≤ j := by rw [TileView.length]; exact left
    rw [pre,step,List.getElem?_append_right past,TileView.length]
    exact rowShot_eq P i xs (j-Tile.before t.runs i)
  · rw [ite_eq_right hit,List.getElem?_eq_none (by rw [TileView.length]; exact not_lt.mp hit)] <;> rfl

def findShot : List (TileView K L) → ℕ → Option (Shot K L)
  | [], _ => none
  | x :: xs, j =>
    if j < x.tile.ticks then x.lookup P j else findShot xs (j-x.tile.ticks)

theorem findShot_eq (xs : List (TileView K L)) (j : ℕ) :
    (findShot P xs j).map Shot.edge = (xs.flatMap (fun x => x.edges P))[j]? := by
  induction xs generalizing j with
  | nil => rfl
  | cons x xs ih =>
    rw [findShot,List.flatMap_cons]
    by_cases hit : j < x.tile.ticks
    · have fits : j < (x.edges P).length := by rw [TileView.length]; exact hit
      rw [ite_eq_left hit,TileView.lookup_eq,List.getElem?_append_left fits]
    · have past : (x.edges P).length ≤ j := by rw [TileView.length]; exact not_lt.mp hit
      rw [ite_eq_right hit,ih,List.getElem?_append_right past,TileView.length]

private theorem rowShot_exposed {xs : List (BandView K L)} {i j : ℕ} {x : Shot K L}
    (ok : rowShot P i xs j = some x) : ∃ l v, x = expose P l v := by
  induction xs generalizing j with
  | nil => contradiction
  | cons y ys ih =>
    rw [rowShot] at ok
    split at ok
    · cases ok
      exact ⟨y.label,columnFile y.source (wordPath (P y.label) y.band.2) i j,rfl⟩
    · exact @ih _ ok

theorem findShot_exposed {xs : List (TileView K L)} {j : ℕ} {x : Shot K L}
    (ok : findShot P xs j = some x) : ∃ l v, x = expose P l v := by
  induction xs generalizing j with
  | nil => contradiction
  | cons y ys ih =>
    rw [findShot] at ok
    split at ok
    · simp only [TileView.lookup] at ok
      split at ok
      · exact rowShot_exposed P ok
      · contradiction
    · exact @ih _ ok

end HasseCounting.Stack.Replay.Batch
