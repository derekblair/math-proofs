import HassePacketFallback

/-! Exact acceptance for each fixed packet sequence, even with
unsupported guides, internal cuts, empty tiles and an arbitrary suffix. -/
namespace HasseCounting.Stack.Replay.Batch

variable {K L : Type} [DecidableEq K] {P : Program K L} {eq : MatchPC L}
  {es : List (Edge K L)} {t : Store K} {s u : State K L Tally}

private theorem failed (P : Program K L) (eq : MatchPC L) (xs : List Packet) :
    xs.foldl (retryPacket P eq) none = none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have step : retryPacket P eq none x = none := by
      change ReaderState.visit P none x.2 = none
      rw [ReaderState.visit_eq]
      rfl
    rw [List.foldl_cons,step,ih]

theorem OnLog.retry_sound (h : OnLog P es t s) {xs : List Packet}
    (ok : xs.foldl (retryPacket P eq) (some s) = some u) :
    OnLog P es t u ∧ unread P es s = xs.flatMap Packet.words ++ unread P es u := by
  induction xs generalizing s with
  | nil =>
    change some s = some u at ok
    cases ok
    exact ⟨h,rfl⟩
  | cons x xs ih =>
    rw [List.foldl_cons] at ok
    cases step : retryPacket P eq (some s) x with
    | none => rw [step,failed] at ok; contradiction
    | some v =>
      rw [step] at ok
      obtain ⟨next,split⟩ := h.retry step
      obtain ⟨last,rest⟩ := ih next ok
      exact ⟨last,by rw [split,rest,List.flatMap_cons,List.append_assoc]⟩

theorem OnLog.retry_stream (h : OnLog P es t s) (eq : MatchPC L)
    (xs : List Packet) (tail : List ℕ) :
    (∃ v, xs.foldl (retryPacket P eq) (some s) = some v ∧ unread P es v = tail) ↔
      unread P es s = xs.flatMap Packet.words ++ tail := by
  constructor
  · rintro ⟨v,ok,rfl⟩
    exact (h.retry_sound ok).2
  · induction xs generalizing s with
    | nil => exact fun split => ⟨s,rfl,split⟩
    | cons x xs ih =>
      intro split
      rw [List.flatMap_cons,List.append_assoc] at split
      obtain ⟨v,step⟩ := h.retry_prefix eq x split
      obtain ⟨next,words⟩ := h.retry step
      rw [List.foldl_cons,step]
      exact ih next (List.append_cancel_left (words.symm.trans split))

theorem OnLog.retry_exact (h : OnLog P es t s) (eq : MatchPC L) (xs : List Packet) :
    (∃ v, xs.foldl (retryPacket P eq) (some s) = some v ∧ v.pc = none) ↔
      unread P es s = xs.flatMap Packet.words := by
  have endTest := h.retry_stream eq xs []
  rw [List.append_nil] at endTest
  rw [← endTest]
  constructor
  · rintro ⟨v,ok,halt⟩
    have time := (h.retry_sound ok).1.halt_iff.mp halt
    refine ⟨v,ok,?_⟩
    rw [unread,time,List.drop_eq_nil_of_le le_rfl,List.map_nil]
  · rintro ⟨v,ok,done⟩
    have last := (h.retry_sound ok).1
    have size := congrArg List.length done
    rw [unread,List.length_map,List.length_drop,List.length_nil] at size
    exact ⟨v,ok,last.halt_iff.mpr (le_antisymm last.le (Nat.sub_eq_zero_iff_le.mp size))⟩

end HasseCounting.Stack.Replay.Batch
