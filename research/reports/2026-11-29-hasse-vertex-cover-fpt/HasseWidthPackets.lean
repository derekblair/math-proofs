import HassePacketTandem
import HasseTandemWidth

/-! An independent submission for the whole unary width builder.
A product opens two empty tapes on its first row and consumes its
counter on its last. Only the intervening rows share an affine file. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.WidthPackets
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def strip (n z : ℕ) : Band := (⟨n,0⟩,z)

def flat (r : Row) : Packet := (.flat,⟨r,1⟩)

def copy (n : ℕ) : Row :=
  [strip n 199,strip 1 5,strip n 39,strip 1 5]

def product (n m : ℕ) : List Packet :=
  let row := strip 1 39 :: copy m
  [flat row, (.cycle 5,⟨row,n-2⟩),
    flat (row ++ [strip 1 5,strip n 39,strip 1 5])]

def doubleRow (n : ℕ) : Row :=
  copy n ++ copy n ++ [strip n 7,strip 1 5]

def drains (ns : List ℕ) : Row :=
  ns.flatMap fun n => [strip n 7,strip 1 5]

/-- The empty input has two failed transfers before the initial one.
No control labels or stack values appear in the submission. -/
def plan (m : ℕ) : List Packet :=
  let cube := m*m*m
  [flat [strip 1 5,strip 1 5,strip 1 9]] ++ product m 1 ++
    [flat (copy m)] ++ product m m ++ product (m*m) m ++
    [flat (doubleRow cube ++ doubleRow (2*cube) ++ doubleRow (4*cube) ++
      drains [m*m,m,m,1,m])]

def check (s : Active) :=
  (plan 66283).foldl (acceptPacket pairedCode pairedMatch) (some s)

/-- Match every position of any successful submission of the right
duration with the independent packed route. The endpoint may be
followed immediately by the mask reader. -/
theorem indexed {I : Input} (p : Tandem I) (h : (Exec.core I).length = 0)
    (start : p.time = widthBoundary I.n) {xs : List Packet} {v : Active}
    (pass : xs.foldl (acceptPacket pairedCode pairedMatch) (some p.lead.state) = some v)
    (stop : v.acc.steps = p.time + finishCost 66283 I.n) :
    (xs.flatMap Packet.words).length = finishCost 66283 I.n ∧
    ∀ j < finishCost 66283 I.n,
      (xs.flatMap Packet.words)[j]? = some (Tandem.predictWidth I (p.time+j)) := by
  obtain ⟨valid,words⟩ := p.lead.valid.retry_sound (strict_retry pass)
  have left : p.time ≤ (pairedLog I).length := p.lead.valid.le
  have right := valid.le
  have size := congrArg List.length words
  simp only [unread,List.length_map,List.length_drop,List.length_append] at size
  have len : (xs.flatMap Packet.words).length = finishCost 66283 I.n := by
    unfold Tandem.time at left stop
    omega
  refine ⟨len,?_⟩
  intro j lt
  have fits : j < (xs.flatMap Packet.words).length := lt_of_lt_of_eq lt len.symm
  have hit := Tandem.predict_width I h j lt
  rw [← start,← List.getElem?_drop] at hit
  simp only [unread,List.map_drop] at words
  change (allCodes I).drop p.time = xs.flatMap Packet.words ++ (allCodes I).drop v.acc.steps at words
  rw [words,List.getElem?_append_left fits] at hit
  exact hit

end HasseCounting.Stack.SampleSweep.Segment.Witness.WidthPackets
