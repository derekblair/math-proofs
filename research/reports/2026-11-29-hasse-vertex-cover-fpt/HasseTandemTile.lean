import HasseTandemCheck
import HasseTileIndex

/-! Check an arbitrary compressed submission one tile at a time.
A tile determines the number of individual calls and their expected
words. Only the original program updates either live stack file. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.Tandem
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

variable {I : Input}

def expected (t : Tile) (base i : ℕ) := (t.wordAt (i-base)).getD 0

private theorem tile_word (t : Tile) (base j : ℕ) (lt : j < t.ticks) :
    t.expand[j]? = some (expected t base (base+j)) := by
  have fits : j < t.expand.length := by rw [Tile.length]; exact lt
  rewrite [expected,Nat.add_sub_cancel_left,Tile.wordAt_eq,List.getElem?_eq_getElem fits]; rfl

def consume (depth : ℕ) : Option (Tandem I) → Tile → Option (Tandem I)
  | none, _ => none
  | some p, t =>
    let r := p.checkBlock depth t.ticks (expected t p.time)
    if r.2 = (p.time+t.ticks,true) then some r.1 else none

/-- Includes a requested tile straddling halt, a zero-length tile,
and a tile with a wrong word followed by a correct tail. -/
theorem consume_iff (p : Tandem I) (depth : ℕ) (t : Tile) (tail : List ℕ) :
    (∃ q, consume depth (some p) t = some q ∧ (allCodes I).drop q.time = tail) ↔
      (allCodes I).drop p.time = t.expand ++ tail := by
  let want := expected t p.time
  let r := p.checkBlock depth t.ticks want
  have live : p.time ≤ pairedTicks I := p.lead.valid.le.trans_eq (paired_log I).2
  have arrives (room : p.time+t.ticks ≤ pairedTicks I) : r.1.time = p.time+t.ticks :=
    (p.block_spec depth t.ticks (.words (compareOne want)) (p.time,true)).1.trans
      (min_eq_left room)
  have decision : consume depth (some p) t =
      if r.2 = (p.time+t.ticks,true) then some r.1 else none := rfl
  rw [decision]
  constructor
  · rintro ⟨q,pass,rest⟩
    by_cases ok : r.2 = (p.time+t.ticks,true)
    · rw [ite_eq_left ok] at pass
      obtain ⟨room,checked⟩ := (p.check_block depth t.ticks want).mp ok
      rw [← Option.some.inj pass,arrives room,← List.drop_drop] at rest
      have front : ((allCodes I).drop p.time).take t.ticks = t.expand := by
        apply List.ext_getElem?
        intro j
        by_cases lt : j < t.ticks
        · rewrite [List.getElem?_take_of_lt lt,List.getElem?_drop,checked j lt,tile_word t p.time j lt]; rfl
        · have past : t.ticks ≤ j := not_lt.mp lt
          have a : (((allCodes I).drop p.time).take t.ticks).length ≤ j := by
            rw [List.length_take]
            exact (min_le_left _ _).trans past
          have b : t.expand.length ≤ j := by rw [Tile.length]; exact past
          rw [List.getElem?_eq_none a,List.getElem?_eq_none b]
      rw [← front,← rest,List.take_append_drop]
    · rw [ite_eq_right ok] at pass
      cases pass
  · intro full
    have size := congrArg List.length full
    rw [List.length_drop,(capture_all I).2,List.length_append,Tile.length] at size
    have room : p.time+t.ticks ≤ pairedTicks I := by omega
    have ok : r.2 = (p.time+t.ticks,true) := by
      apply (p.check_block depth t.ticks want).mpr
      refine ⟨room,?_⟩
      intro j lt
      have fits : j < t.expand.length := by rw [Tile.length]; exact lt
      rw [← List.getElem?_drop,full,List.getElem?_append_left fits]
      exact tile_word t p.time j lt
    refine ⟨r.1,ite_eq_left ok,?_⟩
    rw [arrives room,← List.drop_drop,full,List.drop_left' (Tile.length t)]

end HasseCounting.Stack.SampleSweep.Segment.Witness.Tandem
