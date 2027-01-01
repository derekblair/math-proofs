import HasseMiddleCycle
import HasseTileFrequency
import HasseStreamWindows

/-! Intersect the maximal gaps with the span of a single accepted row
family. Partial gaps at either end must be clipped, and an interval
already observed contributes nothing. This constructs a comparison,
without changing the original list of issued positions. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.MiddleCycle
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def clip (lo hi : ℕ) (xs : Issued.Ranges) : Issued.Ranges :=
  (xs.map fun r => (max lo r.1,min hi r.2)).filter fun r => decide (r.1 < r.2)

theorem clip_iff (lo hi i : ℕ) (xs : Issued.Ranges) :
    Issued.Contains (clip lo hi xs) i ↔
      lo ≤ i ∧ i < hi ∧ Issued.Contains xs i := by
  constructor
  · rintro ⟨r,mem,left,right⟩
    obtain ⟨s,inside,rfl⟩ := List.mem_map.mp (List.mem_filter.mp mem).1
    change max lo s.1 ≤ i at left
    change i < min hi s.2 at right
    exact ⟨by omega,by omega,s,inside,by omega,by omega⟩
  · rintro ⟨le,lt,s,mem,a,b⟩
    have left : max lo s.1 ≤ i := by omega
    have right : i < min hi s.2 := by omega
    refine ⟨(max lo s.1,min hi s.2),?_,left,right⟩
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨s,mem,rfl⟩,
      decide_eq_true (left.trans_lt right)⟩

def missing (s : Active) (t : Tile) (stop : ℕ) (xs : Issued.Ranges) :=
  clip s.acc.steps (s.acc.steps+t.ticks) (Issued.gaps stop xs)

theorem missing_iff {stop n : ℕ} {xs : Issued.Ranges}
    (valid : Issued.count stop xs = some n) (s : Active) (t : Tile) (i : ℕ) :
    Issued.Contains (missing s t stop xs) i ↔
      s.acc.steps ≤ i ∧ i < s.acc.steps+t.ticks ∧ i < stop ∧ ¬ Issued.Contains xs i := by
  rw [missing,clip_iff,(Issued.gaps_exact valid).2 i]

/-- Use the cycle's bisection index on every surviving fragment.
The validity of the original union is only needed to interpret it
as an observation complement, not to prove agreement inside the tile. -/
theorem compare_gaps {I : Input} {s : Active} {fuel m : ℕ} {v : File Bus} {t : Tile}
    (entry : Aligned I s) (ok : discover s fuel m = some (v,t))
    (a b stop : ℕ) (xs : Issued.Ranges) :
    Tandem.checkRanges I a b (fun i => (t.wordAt (i-s.acc.steps)).getD 0)
      (missing s t stop xs) = true := by
  rw [Tandem.check_ranges]
  intro i mem
  rw [missing,clip_iff] at mem
  obtain ⟨lo,hi,_⟩ := mem
  obtain ⟨x,_,_,word,code⟩ := (live entry ok).2 (i-s.acc.steps) (by omega)
  rw [Nat.add_sub_of_le lo] at code
  rewrite [word,code]; rfl

/-- Counts at two local cuts give the frequency on the corresponding
absolute interval of the live execution, even inside a sloping band. -/
theorem frequency {I : Input} {s : Active} {fuel m : ℕ} {v : File Bus} {t : Tile}
    (entry : Aligned I s) (ok : discover s fuel m = some (v,t))
    (z a b : ℕ) (le : a ≤ b) (hi : b ≤ t.ticks) :
    t.countBetween z a b =
      ((((allCodes I).drop (s.acc.steps+a)).take (b-a)).filter (· == z)).length := by
  obtain ⟨_,_,_,_,codes⟩ := packet_slice entry (strict ok).2
  rw [submission,List.flatMap_singleton,Packet.words] at codes
  have fits : b ≤ t.expand.length := by rwa [Tile.length]
  have cut : ((allCodes I).drop s.acc.steps).take b = t.expand.take b := by
    rw [codes,List.take_append_of_le_length fits]
  rw [Tile.countBetween_eq t z a b le,← List.drop_drop,List.take_drop,List.take_drop,
    Nat.add_sub_of_le le,cut]

end HasseCounting.Stack.SampleSweep.Segment.Witness.MiddleCycle
