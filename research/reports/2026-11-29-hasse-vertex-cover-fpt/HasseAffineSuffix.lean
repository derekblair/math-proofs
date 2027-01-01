import HasseActionResume

/-! Keep the actual unconsumed edges as a proof invariant. An action
frequency table alone cannot identify a cut in the execution. -/
namespace HasseCounting.Stack.Replay.Batch

variable {K L : Type} [DecidableEq K] {P : Program K L}
  {es : List (Edge K L)} {t : Store K} {s u : State K L Tally}

structure OnLog (P : Program K L) (es : List (Edge K L)) (t : Store K)
    (s : State K L Tally) : Prop where
  remaining : Linked P (cfg s.pc (memory s.stacks 0)) (es.drop s.acc.steps) (cfg none t)
  counts : Accounted P (es.map (Actions.edgeStamp P)) t s

theorem OnLog.le (h : OnLog P es t s) : s.acc.steps ≤ es.length := by
  obtain ⟨pre,tail,_,split,time,_⟩ := h.counts
  have len := congrArg List.length split
  rw [List.length_map,List.length_append,List.length_map] at len
  omega

theorem OnLog.halt_iff (h : OnLog P es t s) : s.pc = none ↔ s.acc.steps = es.length := by
  constructor
  · intro halt
    rw [(h.counts.done halt).2.1,List.length_map]
  · intro last
    have links := h.remaining
    rw [last,List.drop_eq_nil_of_le le_rfl,Linked] at links
    exact congrArg (fun c => c.l) links

/-- Determinism identifies the suffix as a list of full edges, including
all private storage, even if two action words happen to agree. -/
theorem OnLog.resume (h : OnLog P es t s) (run : Report P Tally.visit s u) :
    OnLog P es t u := by
  refine ⟨?_,h.counts.resume run⟩
  obtain ⟨xs,path,acc⟩ := run
  obtain ⟨tail,_,more⟩ := path.cut h.remaining
  obtain ⟨pre,links,words⟩ := path
  have split := (h.remaining.unique (links.append more) rfl rfl).1
  have time : u.acc.steps = s.acc.steps + pre.length := by
    rw [← acc,(Tally.fold_spec s.acc xs 0).1,← words,List.length_map]
  rw [time,← List.drop_drop,split,List.drop_left' (show pre.length = pre.length from rfl)]
  exact more

def deposit (a : Tally) (r : Jump K L) : State K L Tally :=
  ⟨r.1,r.2.1,a.visit r.2.2⟩

omit [DecidableEq K] in
theorem deposit_time (a : Tally) (r : Jump K L) :
    (deposit a r).acc.steps = a.steps + r.2.2.ticks := by
  change (a.visit r.2.2).steps = _
  rw [(a.visit_spec r.2.2 0).1,Tile.length]

theorem OnLog.deposit {r : Jump K L} (h : OnLog P es t s)
    (path : Follows P s.pc (memory s.stacks 0) r.1 (memory r.2.1 0) r.2.2.expand) :
    OnLog P es t (Batch.deposit s.acc r) := by
  apply h.resume
  refine ⟨[r.2.2],?_,rfl⟩
  rw [List.flatMap_singleton]
  exact path

end HasseCounting.Stack.Replay.Batch
