import URMRibbonBank

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
open Routing
variable {n m : ℕ}

def probeReserve (n m r : ℕ) := reserve n m r+64*(bankSize n m+1)

theorem ask_eq (w : Bus (n+1)) (k : Bus (m+1)) (r : ℕ) (t b : List Bool)
    (p : ℕ) (q d : Bus m) :
    ask w k (ready n m r t b p) q d =
      ⟨query n m r t b w k q d,ready n m r t b (p+probeReserve n m r),[]⟩ := by
  let z := frames (socketLayout n) (condition (fetch (bankLayout n m) b).value q d).value
  have price := debit_eq n m r t z
  dsimp only [z] at price
  simp only [ask,ready,socket_eq,patch_eq,renew_eq]
  rw [price]
  simp only [play_eq,countProbe_eq,clear_eq,query,HeadTape.read_size,
    spanBits_eq,emit_spec,List.append_nil,frames_length,probeReserve,bankSize]

theorem pay_step (p j k : ℕ) : p+k+j*k = p+(j+1)*k := by ring

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.ask_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.pay_step
