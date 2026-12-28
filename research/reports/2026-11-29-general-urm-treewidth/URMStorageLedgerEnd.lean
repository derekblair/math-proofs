import URMStorageLedger
import URMSpindleSplitProbe
import URMSpindleSplitBoot

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (Pack linked size cells)

/-- The last local allowance pays for the terminal pin and
the consumer of its output. Sum the per-block charges first. -/
theorem port_sum {n m r p q : ℕ}
    (h : p ≤ r*localFee n m+edgeBudget n m)
    (g : q ≤ splitFee (2+(n+1))+2*forkFee (cellBits n m)+(3*cellBits n m+2)) :
    p+q ≤ 8*reserve n m r := by
  have cap : p+q ≤ (r+1)*localFee n m := by
    rw [Nat.succ_mul]
    have a : edgeBudget n m +
        (splitFee (2+(n+1))+2*forkFee (cellBits n m)+(3*cellBits n m+2)) ≤ localFee n m := by
      unfold edgeBudget localFee
      omega
    omega
  have b := Nat.mul_le_mul_left (r+1) (local_le n m)
  rw [show (r+1)*(512*(cellBits n m+1)) = 512*(writeCost n m r+(r+1)) by
    unfold writeCost; ring] at b
  unfold reserve
  omega

theorem cover_start {n m r : ℕ} (t b : List Bool) (p : ℕ) :
    let z := measuredPlay (kit n m r) t b
    let a := Spindle.targetHeads ⟨z.1.next.socket,[]⟩ ⟨z.1.bits,[]⟩
    covered ⟨p+z.2.storage,z.2.ports+a.work⟩ (p+reserve n m r) := by
  obtain ⟨out,files,ports⟩ := measuredPlay_spec n m r t b
  refine ⟨Nat.add_le_add_left files p,?_⟩
  rw [mul_add]
  refine le_trans (port_sum ports ?_) (Nat.le_add_left _ _)
  simp only [out,playBits_eq,output_eq,socket_eq]
  exact (Spindle.targetHeads_le (evaluate n m r t b).out.value).trans (by omega)

theorem cover_probe {n m r q h : ℕ} {z : Bill}
    (files : z.storage ≤ reserve n m r)
    (ports : z.ports ≤ r*localFee n m+edgeBudget n m)
    (load : h ≤ 64*(bankSize n m+1))
    (consumer : q ≤ splitFee (2+(n+1))+forkFee (n+1)+forkFee (m+1)) :
    covered ⟨z.storage+h,z.ports+q⟩ (probeReserve n m r) := by
  refine ⟨Nat.add_le_add files load,?_⟩
  rw [probeReserve,mul_add]
  refine le_trans (port_sum ports ?_) (Nat.le_add_right _ _)
  have ge := cell_ge n m
  unfold forkFee at consumer ⊢
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.port_sum
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.cover_start
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.cover_probe
