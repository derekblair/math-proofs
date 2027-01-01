import HasseBandView
import HasseGuidedRow

/-! Save the affine inputs of one traversal, including the inputs of
inner loops. Only the specification enumerates rows and columns. -/
namespace HasseCounting.Stack.Replay.Batch

structure TileView (K L : Type) where
  bands : List (BandView K L)
  count : ℕ

variable {K L : Type} [DecidableEq K] {P : Program K L} {eq : MatchPC L}
  {m : ℕ} {r : Position K L} {bs : Row}

def TileView.tile (x : TileView K L) : Tile :=
  ⟨x.bands.map BandView.band,x.count⟩

def rowEdges (P : Program K L) (xs : List (BandView K L)) (i : ℕ) :=
  xs.flatMap fun x => x.edges P i

def TileView.edges (x : TileView K L) (P : Program K L) :=
  (List.range x.count).flatMap (rowEdges P x.bands)

/-- This collector is used on rows validated by the packet reader.
Its accumulator avoids a recursive return per band. -/
def saveRow (P : Program K L) (eq : MatchPC L) (m : ℕ) :
    Row → Option (Position K L) → List (BandView K L) → List (BandView K L)
  | [], _, acc => acc.reverse
  | b :: bs, some (some l,v), acc =>
    saveRow P eq m bs (readBand P eq m l v b) (⟨l,v,b⟩ :: acc)
  | _ :: _, _, _ => []

theorem saveRow_ok {s : Option (Position K L)}
    (ok : bs.foldl (receive P eq m) s = some r) :
    ∃ xs : List (BandView K L),
      (∀ acc, saveRow P eq m bs s acc = acc.reverse ++ xs) ∧
      xs.map BandView.band = bs ∧ ∃ u, s = some u ∧
      ∀ i ≤ m, Linked P (cfg u.1 (memory u.2 i)) (rowEdges P xs i)
        (cfg r.1 (memory r.2 i)) := by
  induction bs generalizing s with
  | nil =>
    exact ⟨[],fun acc => (List.append_nil acc.reverse).symm,rfl,r,ok,fun _ _ => rfl⟩
  | cons b bs ih =>
    rw [List.foldl_cons] at ok
    obtain ⟨xs,save,bands,u,next,rest⟩ := ih ok
    rcases s with _ | ⟨pc,v⟩
    · contradiction
    cases pc with
    | none => contradiction
    | some l =>
      change readBand P eq m l v b = some u at next
      refine ⟨⟨l,v,b⟩ :: xs,?_,?_,_,rfl,?_⟩
      · intro acc
        rw [saveRow,← show receive P eq m (some (some l,v)) b = readBand P eq m l v b from rfl,
          save,List.reverse_cons,List.append_assoc,List.singleton_append]
      · rw [List.map_cons,bands]
      · intro i le
        exact (readBand_edges next i le).append (rest i le)

def viewRow (P : Program K L) (eq : MatchPC L) (m : ℕ) (bs : Row) (l : L) (v : File K) :=
  saveRow P eq m bs (some (some l,v)) []

theorem viewRow_ok {l : L} {v : File K}
    (ok : bs.foldl (receive P eq m) (some (some l,v)) = some r) :
    let xs := viewRow P eq m bs l v
    xs.map BandView.band = bs ∧ ∀ i ≤ m,
      Linked P (cfg (some l) (memory v i)) (rowEdges P xs i) (cfg r.1 (memory r.2 i)) := by
  obtain ⟨xs,save,bands,u,first,rest⟩ := saveRow_ok ok
  cases first
  have same : viewRow P eq m bs l v = xs := save []
  rw [same]
  exact ⟨bands,rest⟩

theorem viewCycle_ok {l : L} {v line : File K}
    (ok : readCycle P eq l v line bs m = some r) :
    let x := TileView.mk (viewRow P eq m bs l line) (m+1)
    x.tile = ⟨bs,m+1⟩ ∧
      Linked P (cfg (some l) (memory v 0)) (x.edges P) (cfg r.1 (memory r.2 0)) := by
  unfold readCycle at ok
  split at ok
  · rename_i seed
    cases h : bs.foldl (receive P eq m) (some (some l,line)) with
    | none => rw [h] at ok; contradiction
    | some p =>
      obtain ⟨j,t⟩ := p
      rw [h] at ok
      dsimp only at ok
      split at ok
      · rename_i hit
        cases ok
        have same := back_eq hit.1
        subst j
        obtain ⟨bands,steps⟩ := viewRow_ok h
        let xs := viewRow P eq m bs l line
        have row (i : ℕ) (le : i ≤ m) :
            Linked P (cfg (some l) (memory line i)) (rowEdges P xs i)
              (cfg (some l) (memory line (i+1))) := by
          rw [← shift,← hit.2]
          exact steps i le
        have all (n : ℕ) (hn : n ≤ m+1) :
            Linked P (cfg (some l) (memory line 0)) ((List.range n).flatMap (rowEdges P xs))
              (cfg (some l) (memory line n)) := by
          induction n with
          | zero => rfl
          | succ n ih =>
            rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
            exact (ih (by omega)).append (row n (by omega))
        subst v
        refine ⟨?_,?_⟩
        · simp only [TileView.tile,bands]
        · simp only [specialize]
          exact all _ le_rfl
      · contradiction
  · contradiction

end HasseCounting.Stack.Replay.Batch
