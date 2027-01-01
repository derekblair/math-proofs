import URMRibbonPlay

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
open Routing
variable {n m j : ℕ}

theorem sweep_reads {α : Type} {d : ℕ} (p : Layout α d) (offer : α → Cell n m)
    (z : Cell n m) (k : ℕ) (a : Bus k) (s : List Bool) :
    (sweep p offer z k a s).reads = k*d :=
  (HeadTape.sweep_cost p offer k a z s).1

theorem pin_reads (x : PinWord n m j) (b s : List Bool) :
    (plug b s x).reads = bankSize n m + j*cellBits n m := by
  simp only [plug,sweep_reads,bankSize]

theorem skip_reads (x : PinWord n m j) (b : List Bool) :
    (bypassScan b x).reads = bankSize n m := by
  simp only [bypassScan,sweep_reads,bankSize]

theorem block_reads (w : Block n m j) (b s : List Bool) :
    (issueBlock b s w).reads = 3*bankSize n m + 2*j*cellBits n m := by
  simp only [issueBlock,pin_reads,skip_reads]
  ring

theorem file_reads (n m r : ℕ) (t b : List Bool) :
    (executeList n m b t r).reads = prefixReads n m r := by
  induction r with
  | zero => rfl
  | succ j ih =>
    simp only [executeList,advance,ih,HeadTape.read_size,block_reads,prefixReads]

theorem traffic (n m r : ℕ) (t b : List Bool) :
    (evaluate n m r t b).reads = readCost n m r ∧
    (evaluate n m r t b).writes = writeCost n m r := by
  constructor
  · simp only [evaluate,file_reads,HeadTape.read_size,pin_reads,reads_eq]
  · simp only [evaluate,(HeadTape.stack_extent n m r t b).2,emit_spec,
      record_length,writeCost,Nat.succ_mul]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.sweep_reads
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.pin_reads
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.skip_reads
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.block_reads
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.file_reads
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.traffic
