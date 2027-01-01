import URMRibbonFinish

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
open Routing
open Memory.Frame (marks)

def play (n m : ℕ) (u : Kit) (t b : List Bool) :=
  finish n m (startBlocks n m u t b)

theorem play_eq (n m r : ℕ) (t b : List Bool) :
    play n m (kit n m r) t b =
      ⟨⟨evaluate n m r t b,t,b,[],HeadTape.evalFee n m r+r*fee n m⟩,kit n m r,r⟩ := by
  have w : Widths.mk (marks (2+(n+1))) (timers n m r).cell = widths n m := rfl
  have back := final_home n m r t b
  dsimp only at back
  have rest := port_rest (pinLayout n m r)
    ⟨(Serial.execute n m r t b).saved,(Serial.execute n m r t b).pass.rest⟩
  obtain ⟨pass,bank,cost⟩ := HeadTape.execute_spec n m r t b
  simp only [play,start_eq,finish,control,final_port,w,lookup_eq,push_eq,back,rest,clear_eq]
  simp only [Serial.execute_eq,addFee,pass,bank,cost,HeadTape.readPin_eq,
    HeadTape.evalFee,evaluate,HeadTape.read_size,emit_spec,record_length,
    (HeadTape.stack_extent n m r t b).2,widths,timers,kit]
  congr 2 <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.play_eq
