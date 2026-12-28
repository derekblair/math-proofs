import HasseCubeCoverage

/-! Align every slice of the three doublings with the compiled width
clock. Each of the five loops in a doubling includes its failed read.
The statements describe Lean's checker and make no assumption about
the result of any external replay. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.Doubling
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

/-- Absolute cuts. The denominators double with the width. Each
numerator includes one final instruction after the live transfers. -/
def cut (j : ℕ) : ℕ :=
  if j < 50 then 582446611078478 + 291210124287188*j/10
  else if j < 150 then 2038497232514418 + 582420248574375*(j-50)/20
  else 4950598475386293 + 1164840497148749*(j-150)/40

theorem increasing : StrictMono cut := by
  intro i j lt
  unfold cut
  split_ifs <;> omega

/-- Index the cuts by level, loop and position within the loop. This
includes the right endpoint of each loop, shared with the next. -/
theorem request (u k i : ℕ) (level : u < 3) (loop : k < 5) (bound : i ≤ 10*2^u) :
    cut (50*(2^u-1) + k*(10*2^u) + i) =
      582446611078478 + 5*(66283^3*(2^u-1)+u) + k*(66283^3*2^u+1) +
        (66283^3*2^u+1)*i/(10*2^u) := by
  interval_cases u <;> norm_num [cut] at bound ⊢ <;> (try split_ifs) <;> omega

def stop := widthBoundary 0 + finishCost 66283 0

theorem alignment :
    let m := 66283
    let c := m*m*m
    cut 0 = widthBoundary 0 + widthSetupTicks m 0 +
      Layout.mulUCost m m + Layout.mulUCost (m*m) m ∧
    cut 350 = cut 0 + Layout.dblCost c + Layout.dblCost (2*c) + Layout.dblCost (4*c) ∧
    stop = cut 350 + (m*m+1) + (m+1) + (m+1) + 2 + (m+1) := by
  decide +kernel

theorem endpoints :
    cut 0 = 582446611078478 ∧ cut 350 = 10774800961130038 ∧
      cut 350 - cut 0 = 10192354350051560 ∧
      widthBoundary 0 ≤ cut 0 ∧ cut 350 ≤ stop ∧ stop = 10774805354764982 := by
  decide +kernel

theorem coverage (n i : ℕ) :
    Issued.Contains (Tandem.adjacent cut n) i ↔ cut 0 ≤ i ∧ i < cut n :=
  Tandem.adjacent_iff increasing.monotone n i

/-- Query only the original twelve width packets. -/
theorem predicted (i : ℕ) (left : widthBoundary 0 ≤ i) (right : i < stop) :
    (allCodes (Points.antichain 0))[i]? = some (Cube.want i) := by
  have h := (emptyCore_iff (Points.antichain 0)).mpr (Points.antichain_cover 0)
  let j := i - widthBoundary 0
  have fits : j < finishCost 66283 0 := by unfold stop at right; unfold j; omega
  obtain ⟨x,hit,_,word⟩ := WidthPackets.read_compiled (Points.antichain 0) h 0 j fits
  change inspectAt (Points.antichain 0) 0 (widthBoundary 0+j) = some x at hit
  change WidthPackets.readWord (WidthPackets.submission 66283 0) j = some x.code at word
  rw [WidthPackets.submission_zero] at word
  rw [show widthBoundary 0+j = i from Nat.add_sub_of_le left] at hit
  have limit : stop ≤ 54806021878359603266699481585837885 := by decide +kernel
  obtain ⟨y,idx,_,actual⟩ := empty_compiled 0 i (right.trans_le limit)
  change _ = some ((WidthPackets.readWord (WidthPackets.plan 66283) j).getD 0)
  rw [word,Option.some.inj (hit.symm.trans idx)]
  exact actual

theorem checked (a b n : ℕ) (le : n ≤ 350) :
    Tandem.checkRanges (Points.antichain 0) a b Cube.want (Tandem.adjacent cut n) = true := by
  rw [Tandem.check_adjacent _ _ _ _ increasing.monotone,Tandem.check_interval]
  intro i lo hi
  exact predicted i (endpoints.2.2.2.1.trans lo)
    (hi.trans_le ((increasing.monotone le).trans endpoints.2.2.2.2.1))

end HasseCounting.Stack.SampleSweep.Segment.Witness.Doubling
