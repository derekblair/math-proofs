import HasseActionEvents

/-! At any pause the events already seen, followed by those on the
remaining path, give the selected instructions of the original run. -/
namespace HasseCounting.Stack.Replay.Batch

variable {K L : Type} [DecidableEq K] {P : Program K L}
  {es : List (Edge K L)} {t : Store K} {keep : ℕ → Bool}
  {s : State K L Tally} {rev : Events}

structure Tracks (P : Program K L) (es : List (Edge K L)) (t : Store K)
    (keep : ℕ → Bool) (s : State K L Tally) (rev : Events) : Prop where
  path : OnLog P es t s
  order : rev.reverse ++ marked keep s.acc.steps ((es.drop s.acc.steps).map (Actions.edgeStamp P)) =
    marked keep 0 (es.map (Actions.edgeStamp P))

theorem Tracks.prefix (h : Tracks P es t keep s rev) :
    rev.reverse = marked keep 0 ((es.map (Actions.edgeStamp P)).take s.acc.steps) := by
  have eq := marked_append keep 0 ((es.take s.acc.steps).map (Actions.edgeStamp P))
    ((es.drop s.acc.steps).map (Actions.edgeStamp P))
  rw [← List.map_append,List.take_append_drop,List.length_map,List.length_take,
    min_eq_left h.path.le,Nat.zero_add,List.map_take] at eq
  exact List.append_cancel_right (h.order.trans eq)

theorem Tracks.skip {r : Jump K L} (h : Tracks P es t keep s rev)
    (path : Follows P s.pc (memory s.stacks 0) r.1 (memory r.2.1 0) r.2.2.expand)
    (quiet : r.2.2.quiet keep = true) :
    Tracks P es t keep (deposit s.acc r) rev := by
  have next := h.path.deposit (r := r) path
  obtain ⟨tail,split,rest⟩ := path.cut h.path.remaining
  have same := (rest.unique next.remaining rfl rfl).1
  have eq := h.order
  rw [split,same,marked_append,r.2.2.quiet_spec keep quiet,List.nil_append,Tile.length] at eq
  refine ⟨next,?_⟩
  rw [deposit_time] at eq ⊢
  exact eq

def remember (keep : ℕ → Bool) (i : ℕ) (x : Shot K L) (rev : Events) :=
  if keep x.code then (i,x.code) :: rev else rev

theorem Tracks.one {l : L} {v : File K} {a : Tally}
    (h : Tracks P es t keep ⟨some l,v,a⟩ rev) :
    let x := expose P l v
    Tracks P es t keep (x.commit a) (remember keep a.steps x rev) := by
  obtain ⟨next,cut⟩ := h.path.expose
  have eq : rev.reverse ++ marked keep a.steps ((es.drop a.steps).map (Actions.edgeStamp P)) =
      marked keep 0 (es.map (Actions.edgeStamp P)) := h.order
  rw [cut,List.map_cons,(expose_step P l v).2.2,marked,Shot.time] at eq
  refine ⟨next,?_⟩
  rw [remember,Shot.time]
  by_cases test : keep (expose P l v).code = true
  · rw [ite_eq_left test] at eq
    rw [ite_eq_left test,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact eq
  · rw [ite_eq_right test] at eq ⊢
    exact eq

end HasseCounting.Stack.Replay.Batch
