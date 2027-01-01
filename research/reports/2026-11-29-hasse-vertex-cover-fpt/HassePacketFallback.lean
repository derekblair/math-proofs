import HasseGuidedStream

/-! Treat a packet's guide as a hint. If the symbolic reader cannot
check it, retry the same tile on the original file one word at a time.
The retry streams the bands, including spans whose size clips to zero.
A bad word still rejects the entire continuation. -/
namespace HasseCounting.Stack.Replay.Batch

variable {K L : Type} [DecidableEq K] {P : Program K L} {eq : MatchPC L}
  {es : List (Edge K L)} {t : Store K} {s u : State K L Tally}

def retryPacket (P : Program K L) (eq : MatchPC L) (r : ReaderState K L)
    (x : Packet) : ReaderState K L :=
  match acceptPacket P eq r x with
  | some v => some v
  | none => ReaderState.visit P r x.2

/-- A successful strict run takes the symbolic branch at every packet.
In particular an invalid later packet cannot repair an earlier miss. -/
theorem strict_retry {xs : List Packet} {r : ReaderState K L}
    (ok : xs.foldl (acceptPacket P eq) r = some u) :
    xs.foldl (retryPacket P eq) r = some u := by
  have failed (ys : List Packet) :
      ys.foldl (acceptPacket P eq) none = none := by
    induction ys with
    | nil => rfl
    | cons y ys ih => exact ih
  induction xs generalizing r with
  | nil => exact ok
  | cons x xs ih =>
    rw [List.foldl_cons] at ok ⊢
    cases first : acceptPacket P eq r x with
    | none => rw [first,failed] at ok; contradiction
    | some v =>
      rw [retryPacket,first]
      rw [first] at ok
      exact ih ok

def unread (P : Program K L) (es : List (Edge K L)) (s : State K L Tally) :=
  (es.drop s.acc.steps).map (Actions.edgeStamp P)

private theorem strict_step (h : OnLog P es t s) {x : Packet}
    (ok : acceptPacket P eq (some s) x = some u) :
    OnLog P es t u ∧ unread P es s = x.words ++ unread P es u := by
  have one : [x].foldl (acceptPacket P eq) (some s) = some u := ok
  obtain ⟨_,p,start,path,acc⟩ := packets_ok one
  have same : s = p := Option.some.inj start
  subst p
  rw [List.flatMap_singleton] at path
  have next : OnLog P es t u := by
    apply h.resume
    refine ⟨[x.2],?_,acc⟩
    rw [List.flatMap_singleton]
    exact path
  obtain ⟨tail,split,rest⟩ := path.cut h.remaining
  rw [(rest.unique next.remaining rfl rfl).1] at split
  exact ⟨next,split⟩

theorem OnLog.retry (h : OnLog P es t s) {x : Packet}
    (ok : retryPacket P eq (some s) x = some u) :
    OnLog P es t u ∧ unread P es s = x.words ++ unread P es u := by
  unfold retryPacket at ok
  cases pass : acceptPacket P eq (some s) x with
  | some v =>
    rw [pass] at ok
    cases ok
    exact strict_step h pass
  | none =>
    rw [pass] at ok
    change ReaderState.visit P (some s) x.2 = some u at ok
    rw [ReaderState.visit_eq] at ok
    have result := h.supply (zs := x.words) ok
    exact ⟨result.1,result.2.2⟩

/-- A genuine prefix passes even if the supplied guide cannot be used,
including a zero-length submission at halt. -/
theorem OnLog.retry_prefix (h : OnLog P es t s) (eq : MatchPC L) (x : Packet)
    {tail : List ℕ} (split : unread P es s = x.words ++ tail) :
    ∃ v, retryPacket P eq (some s) x = some v := by
  unfold retryPacket
  cases acceptPacket P eq (some s) x with
  | some v => exact ⟨v,rfl⟩
  | none =>
    obtain ⟨v,pass,_⟩ := h.supply_all
    change ReaderState.feed P (some s) (unread P es s) = some v at pass
    rw [split,ReaderState.feed_append] at pass
    change ∃ w, ReaderState.visit P (some s) x.2 = some w
    rw [ReaderState.visit_eq]
    change ∃ w, ReaderState.feed P (some s) x.words = some w
    cases hit : ReaderState.feed P (some s) x.words with
    | none => rw [hit] at pass; cases pass
    | some w => exact ⟨w,rfl⟩

end HasseCounting.Stack.Replay.Batch
