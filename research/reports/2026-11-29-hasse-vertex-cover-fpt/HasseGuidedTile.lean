import HasseGuidedRow
import HasseTileRuns

/-! A tag distinguishes the total one-step fallback, a flat run and
a family of rows. Only the latter needs a bound for finding the first
return. No proposed label, tape or output crosses this interface. -/
namespace HasseCounting.Stack.Replay.Batch
variable {K L : Type} [DecidableEq K] {P : Program K L} {eq : MatchPC L}
  {l : L} {v : File K} {fuel cap : ℕ} {t : Tile} {r : Position K L}

inductive Guide where
  | literal
  | flat
  | cycle (fuel : ℕ)

def readTile (P : Program K L) (eq : MatchPC L) (l : L) (v : File K)
    (t : Tile) : Guide → Option (Position K L)
  | .literal =>
    let y := single P l v
    if t.count = 1 ∧ t.runs = y.2.2.runs then some (y.1,y.2.1) else none
  | .flat =>
    if t.count = 1 then t.runs.foldl (receive P eq 0) (some (some l,v)) else none
  | .cycle n =>
    match t.count with
    | 0 => none
    | m+1 =>
      match loop P eq 0 l n l v with
      | none => none
      | some (w,_) => readCycle P eq l v (predict v w) t.runs m

def Tile.Solid (x : Tile) : Prop :=
  x.runs.all (fun b => b.1.positive (x.count-1)) = true

theorem readTile_ok {g : Guide} (ok : readTile P eq l v t g = some r) :
    t.Solid ∧ Follows P (some l) (memory v 0) r.1 (memory r.2 0) t.expand := by
  obtain ⟨bs,n⟩ := t
  cases g with
  | literal =>
    simp only [readTile] at ok
    split at ok
    · rename_i hit
      cases ok
      obtain ⟨rfl,rfl⟩ := hit
      exact ⟨rfl,single_ok P l v⟩
    · contradiction
  | flat =>
    simp only [readTile] at ok
    split at ok
    · rename_i h
      subst n
      obtain ⟨pos,u,e,steps⟩ := receive_ok ok
      cases e
      refine ⟨pos,?_⟩
      change Follows P _ _ _ _ (expand 0 bs ++ [])
      rw [List.append_nil]
      exact steps 0 le_rfl
    · contradiction
  | cycle depth =>
    cases n with
    | zero => contradiction
    | succ m =>
      simp only [readTile] at ok
      split at ok
      · contradiction
      · exact readCycle_ok ok

theorem read_literal (P : Program K L) (eq : MatchPC L) (l : L) (v : File K) :
    let y := single P l v
    readTile P eq l v y.2.2 .literal = some (y.1,y.2.1) := by
  dsimp only
  rw [readTile]
  exact ite_eq_left ⟨rfl,rfl⟩

theorem read_flat {x : Chunk K L} (ok : band P eq 0 l v = some x) :
    readTile P eq l v ⟨[x.2.2],1⟩ .flat = some (x.1,x.2.1) := by
  rw [readTile,ite_eq_left rfl]
  exact read_produced_band ok

private theorem read_checked {m : ℕ} {x : File K × Tile} {w : Turn K}
    (first : loop P eq 0 l fuel l v = some w)
    (ok : check P eq fuel m l v (predict v w.1) = some x) :
    readTile P eq l v x.2 (.cycle fuel) = some (some l,x.1) := by
  obtain ⟨count,pass⟩ := read_produced_cycle ok
  obtain ⟨s,bs⟩ := w
  rw [readTile,count]
  simp only [first]
  exact pass

/-- In either success branch the receiver reconstructs the line from
one return and takes the supplied count directly. It never computes
the cap or retries the family with a different row count. -/
theorem read_trial {x : File K × Tile} (ok : trial P eq fuel l v cap = some x) :
    readTile P eq l v x.2 (.cycle fuel) = some (some l,x.1) := by
  unfold trial at ok
  cases first : loop P eq 0 l fuel l v with
  | none => rw [first] at ok; contradiction
  | some u =>
    obtain ⟨w,bs⟩ := u
    rw [first] at ok
    dsimp only at ok
    split at ok
    · contradiction
    · split at ok
      · rename_i result hit
        cases ok
        exact read_checked first hit
      · exact read_checked first ok

end HasseCounting.Stack.Replay.Batch
