import HasseGapBatch
import HasseGapConstant
import HassePacketRemainder

/-! Check a proposed list of whole constant gaps against a table
made from strict packets. Look up each request, so that an absent
interval cannot pass vacuously. Packet words are never expanded by
the test. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.GapPackets
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def frequency (z : ℕ) (r : Receipt) :=
  (r.1,((r.2.map Prod.snd).foldl Tally.visit Tally.start).hits z)

def confirms (z : ℕ) (rows : List Receipt) (ys : Issued.Ranges) : Bool :=
  let table := rows.map (frequency z)
  ys.all fun r => decide ((r,r.2-r.1) ∈ table)

def without (ys : Issued.Ranges) (rows : List Receipt) :=
  rows.filter fun r => !Issued.selectedGap ys r.1

variable {I : Input} {xs : Issued.Ranges} {rows : List Receipt} {stop : ℕ}

theorem frequencies (eq : rows.map decode = xs.map (reference I)) (z : ℕ) :
    rows.map (frequency z) = xs.map fun r => (r,GapFrequency.occurrences I r z) := by
  let hits := fun r : (ℕ × ℕ) × List ℕ => (r.1,(r.2.filter (· == z)).length)
  have mapped := congrArg (List.map hits) eq
  rw [List.map_map,List.map_map] at mapped
  refine Eq.trans ?_ mapped
  apply List.map_congr_left
  intro r _
  have expansion : (r.2.map Prod.snd).flatMap Tile.expand = r.2.flatMap Packet.words := by
    rewrite [List.flatMap_map]; rfl
  change frequency z r = (r.1,((r.2.flatMap Packet.words).filter (· == z)).length)
  rw [frequency,(Tally.fold_spec Tally.start (r.2.map Prod.snd) z).2,expansion,
    show Tally.start.hits z = 0 by simp [Tally.start,Tally.hits],Nat.zero_add]

/-- Acceptance establishes gap membership as well as the result
of the separate individual checker, with arbitrary search depths. -/
theorem confirms_iff (eq : rows.map decode = xs.map (reference I))
    (fits : stop ≤ pairedTicks I) (order : Issued.Spaced 0 stop xs)
    (z a b : ℕ) (ys : Issued.Ranges) :
    confirms z rows ys = true ↔ ∀ r ∈ ys, r ∈ xs ∧
      Tandem.checkInterval I a b (fun _ => z) r = true := by
  simp only [confirms,List.all_eq_true,decide_eq_true_eq,frequencies eq z]
  constructor
  · rintro all ⟨lo,hi⟩ hr
    obtain ⟨r,mem,same⟩ := List.mem_map.mp (all (lo,hi) hr)
    obtain ⟨rfl,count⟩ := Prod.mk.inj same
    exact ⟨mem,(GapFrequency.full_iff z a b ((order.bounds mem).2.2.trans fits)).mp count⟩
  · intro all
    rintro ⟨lo,hi⟩ hr
    obtain ⟨mem,test⟩ := all (lo,hi) hr
    have count := (GapFrequency.full_iff z a b ((order.bounds mem).2.2.trans fits)).mpr test
    exact List.mem_map.mpr ⟨_,mem,congrArg (Prod.mk (lo,hi)) count⟩

theorem without_eq (eq : rows.map decode = xs.map (reference I)) (ys : Issued.Ranges) :
    (without ys rows).map decode =
      (xs.filter fun r => !Issued.selectedGap ys r).map (reference I) := by
  have h := congrArg (List.filter fun r : (ℕ × ℕ) × List ℕ =>
    !Issued.selectedGap ys r.1) eq
  rw [List.filter_map,List.filter_map] at h
  exact h

end HasseCounting.Stack.SampleSweep.Segment.Witness.GapPackets
