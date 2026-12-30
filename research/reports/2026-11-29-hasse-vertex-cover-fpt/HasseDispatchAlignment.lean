import HasseDispatchChain
import HasseProbeFile

/-! Relate the compositional clock to the independent polynomial and
the absolute cuts of the native checker. A single outside trace family
suffices, with no restart or register hypothesis at any of those cuts. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Dispatch
open Routines Transfer Probes
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def clocks (k : ℕ) :=
  let a := arrival width k
  let b := 7*(width+1)+a
  [k,a,b,b+Div.ticks width width,callTicks width+a]

private theorem times : (List.range 49).all
    (fun k => decide (7*(width+1)+arrival width k = entry k)) = true := by
  decide +kernel

theorem clock_eq (k : ℕ) (valid : k < 49) :
    7*(width+1)+arrival width k = entry k :=
  of_decide_eq_true (List.all_eq_true.mp times k (List.mem_range.mpr valid))

/-- Physical counts are per slice. No observation follows from these sums. -/
theorem probe15 :
    let a := fileScan 15
    a.phase = 1 ∧ a.parts = 56 ∧
    a.clock 0 = 83220340872928200847017994199745 ∧
    a.clock 56 = 83220340872928203002003670066170 ∧
    a.tally (· / 8192) = 263059774880 ∧
    a.tally (fun n => n%8192/256) = 168 ∧ a.tally (· % 256) = 6457 ∧
    a.size = 2154985675866425 := by
  decide +kernel

def physical (p : ℕ) :=
  let a := fileScan p
  [a.phase, a.parts, a.size, a.tally (· / 8192),
    a.tally (fun n => n%8192/256), a.tally (· % 256)]

theorem sample_four :
    physical 17 = [2,56,990145178717877,120867331368,560,7861] ∧
    physical 18 = [1,56,1572565427292250,191963553096,1288,90] ∧
    physical 19 = [0,56,2154985675866623,263059774880,168,6655] := by
  decide +kernel

def remaining := 53742248825462111929352931080278889
def haltClock := 54806021878359603266699481585837885

theorem final_clock : remaining + (callTicks width + arrival width 48) = haltClock := by
  decide +kernel

variable {K L : Type} [DecidableEq K] {P : Program K L} {initial : Option L} {s : Store K}

namespace Caller
variable (c : Caller P pad initial s)

def labelAt (p : ℕ) := c.label (.run false false (scanPC (phase p)))

def fileAt (p j : ℕ) :=
  c.wire.embed (c.rest (p/4)) (registers (live width (Probes.index p) (phase p) (Probes.column p+j)))

theorem aligned (k : ℕ) (valid : k < 49) :
    Trace P initial s (some (c.label (.run false false .start)))
      (c.wire.embed (c.rest k) (ready pad 0)) (entry k) := by
  rw [← clock_eq k valid]
  exact c.dispatch (by decide) k valid

/-- Include the final right endpoint. It has the returned file even
though the native slice did not issue that endpoint's instruction. -/
theorem at_offset {p j : ℕ} (valid : p < 196) (limit : j ≤ hi p-lo p) :
    Trace P initial s (some (c.labelAt p)) (c.fileAt p j) (lo p+j) := by
  obtain ⟨row,pass,positive,room,_,_,base⟩ := Probes.address p valid
  have part := column_trace pad (Probes.index p) (phase p) (Probes.column p+j)
    row pass (by omega) (by omega)
  have front := c.aligned (p/4) (by omega)
  have path := trace_mount_aux c.site (c.rest (p/4)) part rfl
  have time : lo p+j = Probes.index p*(4*width+5)+1+phase p*(width+1)+(Probes.column p+j)+Probes.start p := by
    rw [base]
    omega
  rw [time]
  exact front.append path

theorem cut {p j : ℕ} (valid : p < 196) (limit : j ≤ (fileScan p).parts) :
    Trace P initial s (some (c.labelAt p))
      (c.wire.embed (c.rest (p/4)) (registers ((fileScan p).state j))) ((fileScan p).clock j) := by
  have pos := (file_valid p valid).2.2.2.2.1
  have bound : (fileScan p).offset j ≤ (fileScan p).size := by
    have h : (fileScan p).offset j ≤ (fileScan p).offset (fileScan p).parts :=
      Nat.div_le_div_right (Nat.mul_le_mul_left _ limit)
    simpa only [Scan.offset,Nat.mul_div_cancel _ pos] using h
  exact c.at_offset (p := p) (j := (fileScan p).offset j) valid bound

/-- Finish from the actual 49th return, including the continuation's
last transition. No earlier halt can have a different duration. -/
theorem halt {t : Store K} (tail : Trace P (some (c.next ()))
    (c.wire.embed (c.rest 48) (output pad)) none t remaining) :
    Trace P initial s none t haltClock ∧
    ∀ {u n}, Trace P initial s none u n → n = haltClock := by
  have whole := (c.returned (by decide) 48 (by decide)).append tail
  rw [show remaining + (callTicks (pad+1) + arrival (pad+1) 48) = haltClock from final_clock] at whole
  exact ⟨whole,fun h => h.halt_length whole⟩

end Caller
end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Dispatch
