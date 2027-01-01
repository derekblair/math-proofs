import HasseWidthPackets

/-! Single actions of the unary width builder. A counter branch
visits a different label, so the producer must keep its first
instruction even when many marks remain on the counter. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.WidthPackets
open Replay.Batch
set_option maxHeartbeats 1200000

def unitMarks (n : ℕ) : Tape :=
  if n = 0 then [] else [(true,⟨(n : ℤ),0⟩)]

variable {K L : Type} [DecidableEq K] {P : Program K L} {eq : MatchPC L}
  {l j : L} {v : File K} {m : ℕ} {X Y : K} {f : Option Bool → Code K L}

theorem strip_read_other (ne : Y ≠ X) (t : Tape) (v : File K) :
    read Y (writeTape X t v) = read Y v := by
  induction v with
  | nil => simp [writeTape,Replay.Batch.read,ne]
  | cons p v ih =>
    obtain ⟨k,w⟩ := p
    by_cases h : X = k
    · subst k
      simp [writeTape,Replay.Batch.read,ne]
    · simp [writeTape,Replay.Batch.read,h,ih]

theorem band_miss (code : P l = .take X f) (stop : f none = .jump j)
    (hx : read X v = []) :
    band P eq m l v = some (some j,writeTape X [] v,strip 1 5) := by
  have first : compiledIssue P l m Span.one v =
      some (some j,writeTape X [] v,[(X,0)]) := by
    rw [compiledIssue_eq P l m Span.one v (by decide),code,issue,hx]
    change prepend Span.one X 0 (issue m Span.one (f none) (writeTape X [] v)) = _
    rewrite [stop]; rfl
  have cap : capacity v [(X,0)] = Span.one := by
    simp only [capacity,List.filterMap_cons,List.filterMap_nil,hx]; rfl
  rw [band,first]
  dsimp only
  rewrite [cap]; rfl

theorem read_miss (code : P l = .take X f) (stop : f none = .jump j)
    (hx : read X v = []) :
    readBand P eq m l v (strip 1 5) = some (some j,writeTape X [] v) :=
  read_produced_band (band_miss (eq := eq) (m := m) code stop hx)

theorem band_counter {rem : Tape} (code : P l = .take X f)
    (go : f (some true) = .put Y true (.jump j))
    (diff : j ≠ l) (ne : X ≠ Y) (hx : pull m Span.one (read X v) = some (some true,rem)) :
    band P eq m l v = some (some j,
      writeTape Y (push m Span.one true (read Y v)) (writeTape X rem v),strip 1 39) := by
  have first : compiledIssue P l m Span.one v = some (some j,
      writeTape Y (push m Span.one true (read Y v)) (writeTape X rem v),[(X,2),(Y,4)]) := by
    rw [compiledIssue_eq P l m Span.one v (by decide),code,issue,hx]
    change prepend Span.one X 2 (issue m Span.one (f (some true)) (writeTape X rem v)) = _
    rewrite [go,issue,strip_read_other ne.symm]; rfl
  have short : ¬ (1 < (capacity v [(X,2),(Y,4)]).base ∧ Replay.Batch.back eq l (some j) = true) :=
    fun h => diff (eq.sound h.2)
  rw [band,first]
  dsimp only
  rewrite [ite_eq_right short]; rfl

theorem read_counter {rem : Tape} (code : P l = .take X f)
    (go : f (some true) = .put Y true (.jump j))
    (diff : j ≠ l) (ne : X ≠ Y) (hx : pull m Span.one (read X v) = some (some true,rem)) :
    readBand P eq m l v (strip 1 39) = some (some j,
      writeTape Y (push m Span.one true (read Y v)) (writeTape X rem v)) :=
  read_produced_band (band_counter (eq := eq) code go diff ne hx)

theorem read_put (code : P l = .put X true (.jump j)) :
    readBand P eq m l v (strip 1 9) =
      some (some j,writeTape X (push m Span.one true (read X v)) v) := by
  have first : compiledIssue P l m Span.one v =
      some (some j,writeTape X (push m Span.one true (read X v)) v,[(X,4)]) := by
    rewrite [compiledIssue_eq P l m Span.one v (by decide),code]; rfl
  exact accept_band (eq := eq) (by simp [Span.one,Span.positive,Span.val]) first (.inl rfl)

end HasseCounting.Stack.SampleSweep.Segment.Witness.WidthPackets
