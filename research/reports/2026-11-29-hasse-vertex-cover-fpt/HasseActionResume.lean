import HasseActionTally
import HasseAffineDrive

/-! A paused tally carries its own evidence of which prefix was consumed.
The invariant below is relative to a fixed literal stream. The remainder
begins at exactly the returned control label and stack file. -/
namespace HasseCounting.Stack.Replay.Batch

variable {K L : Type} [DecidableEq K] {P : Program K L}
  {zs : List ℕ} {t : Store K} {s r : State K L Tally}

def Accounted (P : Program K L) (zs : List ℕ) (t : Store K) (s : State K L Tally) : Prop :=
  ∃ (pre : List ℕ) (es : List (Edge K L)),
    Linked P (cfg s.pc (memory s.stacks 0)) es (cfg none t) ∧
    zs = pre ++ es.map (Actions.edgeStamp P) ∧
    s.acc.steps = pre.length ∧
    s.acc.runs = pre.foldl WordRuns.one WordRuns.start ∧
    ∀ z, s.acc.hits z = (pre.filter (· == z)).length

theorem Accounted.resume (h : Accounted P zs t s) (path : Report P Tally.visit s r) :
    Accounted P zs t r := by
  obtain ⟨pre,es,full,split,time,runs,counts⟩ := h
  obtain ⟨xs,steps,acc⟩ := path
  obtain ⟨tail,more,links⟩ := steps.cut full
  refine ⟨pre ++ xs.flatMap Tile.expand,tail,links,?_,?_,?_,?_⟩
  · rw [split,more,List.append_assoc]
  · rw [← acc,(Tally.fold_spec s.acc xs 0).1,time,List.length_append]
  · rw [← acc,Tally.runs_fold,runs,List.foldl_append]
  · intro z
    rw [← acc,(Tally.fold_spec s.acc xs z).2,counts,List.filter_append,List.length_append]

theorem Accounted.runs_prefix (h : Accounted P zs t s) :
    s.acc.runs = (zs.take s.acc.steps).foldl WordRuns.one WordRuns.start := by
  obtain ⟨pre,es,_,split,time,runs,_⟩ := h
  have take (xs ys : List ℕ) : (xs ++ ys).take xs.length = xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.cons_append,List.length_cons,List.take_succ_cons,ih]
  rw [split,time,take,runs]

theorem Accounted.pause (h : Accounted P zs t s) (eq : MatchPC L)
    (depth fuel : ℕ) (stop : L → File K → Bool) :
    Accounted P zs t (walk P eq depth Tally.visit stop fuel s) :=
  h.resume (walk_ok P eq depth Tally.visit stop fuel s)

theorem Accounted.finishes (h : Accounted P zs t s) : Finishes P s.pc s.stacks := by
  obtain ⟨_,es,links,_⟩ := h
  exact ⟨es,t,links⟩

def finishTally (P : Program K L) (eq : MatchPC L) (depth : ℕ)
    (s : State K L Tally) (h : Finishes P s.pc s.stacks) : State K L Tally :=
  drive P eq depth Tally.visit s.acc s.pc s.stacks h

/-- No clock enters the continuation. Use the existence of the unconsumed
suffix only to justify the equivalent bounded walk in the proof. -/
theorem Accounted.finish (h : Accounted P zs t s) (eq : MatchPC L) (depth : ℕ) :
    let u := finishTally P eq depth s h.finishes
    u.pc = none ∧ Accounted P zs t u := by
  obtain ⟨es,u,links⟩ := h.finishes
  have halt : (walk P eq depth Tally.visit (fun _ _ => false) es.length s).pc = none := by
    by_contra live
    obtain ⟨words,pre,le⟩ := walk_live P eq depth Tally.visit es.length s live
    obtain ⟨tail,split,more⟩ := pre.cut links
    have len := congrArg List.length split
    rw [List.length_map,List.length_append,List.length_map] at len
    have empty : tail = [] := List.length_eq_zero_iff.mp (by omega)
    rw [empty,Linked] at more
    exact live (congrArg (fun c => c.l) more)
  dsimp only [finishTally]
  rw [drive_eq Tally.visit es.length s h.finishes halt]
  exact ⟨halt,h.pause eq depth es.length (fun _ _ => false)⟩

theorem Accounted.done (h : Accounted P zs t s) (halt : s.pc = none) :
    memory s.stacks 0 = t ∧ s.acc.steps = zs.length ∧
      ∀ z, s.acc.hits z = (zs.filter (· == z)).length := by
  obtain ⟨pre,es,links,split,time,_,counts⟩ := h
  rw [halt] at links
  cases es with
  | nil =>
    rw [Linked] at links
    rw [split,List.map_nil,List.append_nil]
    exact ⟨congrArg (fun c => c.stk) links,time,counts⟩
  | cons e es =>
    have bad := links.2.1
    cases bad

end HasseCounting.Stack.Replay.Batch
