import HasseStrictSlice
import HasseWidthAcceptance

/-! Recover a strictly readable representation of a submitted word
stream. Only the requested duration drives packet production. Compare
the proposed words separately, without constructing either expansion. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.Tandem
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

variable {I : Input}

def durationOf (xs : List Packet) := (xs.map Prod.snd).foldl charge 0

theorem durationOf_eq (xs : List Packet) :
    durationOf xs = (xs.flatMap Packet.words).length := by
  rewrite [durationOf,charge_eq,Nat.zero_add,List.flatMap_map]; rfl

private def compareBack (xs ys : List Packet) : ℕ → Bool
  | 0 => true
  | n+1 => if WidthPackets.readWord xs n = WidthPackets.readWord ys n
      then compareBack xs ys n else false

private theorem compareBack_eq (xs ys : List Packet) (n : ℕ) :
    compareBack xs ys n = true ↔
      ∀ j < n, (xs.flatMap Packet.words)[j]? = (ys.flatMap Packet.words)[j]? := by
  induction n with
  | zero => simp [compareBack]
  | succ n ih =>
    rw [compareBack,WidthPackets.readWord_eq,WidthPackets.readWord_eq]
    split
    · rename_i same
      rw [ih]
      constructor
      · intro ok j lt
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with less | rfl
        · exact ok j less
        · exact same
      · exact fun ok j lt => ok j (Nat.lt_succ_of_lt lt)
    · rename_i bad
      exact iff_of_false Bool.false_ne_true (fun ok => bad (ok n (Nat.lt_succ_self n)))

def sameWords (xs ys : List Packet) :=
  durationOf xs == durationOf ys && compareBack xs ys (durationOf xs)

theorem sameWords_iff (xs ys : List Packet) :
    sameWords xs ys = true ↔ xs.flatMap Packet.words = ys.flatMap Packet.words := by
  rw [sameWords,Bool.and_eq_true,beq_iff_eq,compareBack_eq,durationOf_eq,durationOf_eq]
  constructor
  · rintro ⟨size,ok⟩
    apply List.ext_getElem?
    intro j
    by_cases lt : j < (xs.flatMap Packet.words).length
    · exact ok j lt
    · have past := not_lt.mp lt
      have pastY : (ys.flatMap Packet.words).length ≤ j := size ▸ past
      rw [List.getElem?_eq_none past,List.getElem?_eq_none pastY]
  · intro h
    rw [h]
    exact ⟨rfl,fun _ _ => rfl⟩

def repack (p : Tandem I) (depth : ℕ) (xs : List Packet) :=
  strictSlice pairedCode pairedMatch depth (durationOf xs) p.lead.state

theorem repack_spec (p : Tandem I) (depth : ℕ) (xs : List Packet) :
    let ys := p.repack depth xs
    ∃ v, ys.foldl (acceptPacket pairedCode pairedMatch) (some p.lead.state) = some v ∧
      v.acc.steps = min (p.time + durationOf xs) (pairedTicks I) ∧
      ys.flatMap Packet.words = ((allCodes I).drop p.time).take (durationOf xs) := by
  obtain ⟨v,pass,_,time,words⟩ := p.lead.valid.strictSlice pairedMatch depth (durationOf xs)
  rw [(paired_log I).2] at time
  rw [unread,List.map_drop] at words
  exact ⟨v,pass,time,words⟩

/-- An unsupported guide, a clipped span or an empty packet may
change the grouping. No change to the ordered action list is allowed. -/
theorem repack_iff (p : Tandem I) (depth : ℕ) (xs : List Packet) :
    sameWords (p.repack depth xs) xs = true ↔ ∃ u, p.receive xs = some u := by
  obtain ⟨_,_,_,words⟩ := p.repack_spec depth xs
  rw [sameWords_iff,words,durationOf_eq]
  let tail := (allCodes I).drop p.time
  constructor
  · intro front
    have split := List.take_append_drop (xs.flatMap Packet.words).length tail
    change tail.take (xs.flatMap Packet.words).length = xs.flatMap Packet.words at front
    rw [front] at split
    have ready := p.lead.valid.retry_stream pairedMatch xs (tail.drop (xs.flatMap Packet.words).length)
    simp only [unread,List.map_drop] at ready
    obtain ⟨u,pass,_⟩ := ready.mpr split.symm
    exact ⟨u,pass⟩
  · rintro ⟨u,pass⟩
    obtain ⟨_,split⟩ := p.lead.valid.retry_sound (xs := xs) (eq := pairedMatch) pass
    simp only [unread,List.map_drop] at split
    change (allCodes I).drop p.time = xs.flatMap Packet.words ++ (allCodes I).drop u.acc.steps at split
    rw [split,List.take_left]

end HasseCounting.Stack.SampleSweep.Segment.Witness.Tandem
