import HasseGuidedBand

/-! A supplied row executes once on affine tapes. Its endpoint
condition links the end of row i to the start of row i+1, even when
the lengths of adjacent bands change in opposite directions. -/
namespace HasseCounting.Stack.Replay.Batch
variable {K L : Type} [DecidableEq K] {P : Program K L} {eq : MatchPC L}
  {l : L} {v line : File K} {m fuel : ℕ} {bs : Row} {r : Position K L}

def receive (P : Program K L) (eq : MatchPC L) (m : ℕ) :
    Option (Position K L) → Band → Option (Position K L)
  | some (some l,v), b => readBand P eq m l v b
  | _, _ => none

theorem receive_ok {s : Option (Position K L)}
    (ok : bs.foldl (receive P eq m) s = some r) :
    bs.all (fun b => b.1.positive m) = true ∧
    ∃ u, s = some u ∧ ∀ i ≤ m, Follows P u.1 (memory u.2 i) r.1 (memory r.2 i) (expand i bs) := by
  induction bs generalizing s with
  | nil => exact ⟨rfl,r,ok,fun _ _ => .nil⟩
  | cons b bs ih =>
    rw [List.foldl_cons] at ok
    obtain ⟨pos,u,next,rest⟩ := ih ok
    rcases s with _ | ⟨pc,w⟩
    · contradiction
    cases pc with
    | none => contradiction
    | some j =>
      obtain ⟨good,first⟩ := readBand_ok (P := P) (eq := eq) (m := m) (l := j) (v := w)
        (b := b) next
      refine ⟨by rw [List.all_cons,good,pos] <;> rfl,_,rfl,?_⟩
      intro i le
      exact (first i le).append (rest i le)

def readCycle (P : Program K L) (eq : MatchPC L) (l : L)
    (v line : File K) (bs : Row) (m : ℕ) : Option (Position K L) :=
  if mapFile (Span.fixAt 0) line = v then
    match bs.foldl (receive P eq m) (some (some l,line)) with
    | none => none
    | some (j,t) =>
      if back eq l j = true ∧ t = mapFile Span.next line then
        some (some l,mapFile (Span.fixAt (m+1)) line)
      else none
  else none

theorem readCycle_ok (ok : readCycle P eq l v line bs m = some r) :
    bs.all (fun b => b.1.positive m) = true ∧
    Follows P (some l) (memory v 0) r.1 (memory r.2 0) (Tile.mk bs (m+1)).expand := by
  unfold readCycle at ok
  split at ok
  · rename_i seed
    cases h : bs.foldl (receive P eq m) (some (some l,line)) with
    | none => rw [h] at ok; contradiction
    | some x =>
      obtain ⟨j,t⟩ := x
      rw [h] at ok
      dsimp only at ok
      split at ok
      · rename_i hit
        cases ok
        obtain ⟨pos,u,e,steps⟩ := receive_ok h
        cases e
        have pc := back_eq hit.1
        subst j
        have row (i : ℕ) (le : i ≤ m) :
            Follows P (some l) (memory line i) (some l) (memory line (i+1)) (expand i bs) := by
          rw [← shift,← hit.2]
          exact steps i le
        have all (n : ℕ) (hn : n ≤ m+1) :
            Follows P (some l) (memory line 0) (some l) (memory line n)
              ((List.range n).flatMap fun i => expand i bs) := by
          induction n with
          | zero => exact .nil
          | succ n ih =>
            rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
            exact (ih (by omega)).append (row n (by omega))
        subst v
        refine ⟨pos,?_⟩
        simp only [specialize]
        exact all _ le_rfl
      · contradiction
  · contradiction

theorem read_produced_cycle {x : File K × Tile}
    (ok : check P eq fuel m l v line = some x) :
    x.2.count = m+1 ∧ readCycle P eq l v line x.2.runs m = some (some l,x.1) := by
  unfold check at ok
  split at ok
  · rename_i seed
    cases h : loop P eq m l fuel l line with
    | none => rw [h] at ok; contradiction
    | some pair =>
      obtain ⟨t,rs⟩ := pair
      rw [h] at ok
      dsimp only at ok
      split at ok
      · rename_i slope
        cases ok
        have pass := loop_fold (receive P eq m) (fun a => read_produced_band a) h
        refine ⟨rfl,?_⟩
        change readCycle P eq l v line rs m = _
        rw [readCycle,ite_eq_left seed,show rs.foldl (receive P eq m) (some (some l,line)) =
          some (some l,t) from pass.1]
        exact ite_eq_left ⟨pass.2,slope⟩
      · contradiction
  · contradiction

end HasseCounting.Stack.Replay.Batch
