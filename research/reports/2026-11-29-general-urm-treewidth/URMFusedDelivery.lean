import URMFusedWidth
import URMFusedExecute

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused
open KeyBits Linker Linker.Template Linker.Producer Returns
open TableTape.Tags (scriptCharge)
variable {b w h k n m : ℕ}

/-- Number of lane writes. Both flags of each literal enter
ports. Headers, dimension tags and arity markers do not. -/
def lanes : Script b w n m → ℕ
  | .leaf us xs => subtotal dataBits us + subtotal literalBits xs
  | .one c us gs => lanes c + subtotal dataBits us + subtotal (subtotal literalBits) gs
  | .two x y us gs =>
    lanes x + lanes y + subtotal dataBits us + subtotal (subtotal (subtotal literalBits)) gs

theorem partition_bits (data : Script b w n m) :
    (tape data).length =
      2*nodes data + Frames.headers data + scriptCharge TableTape.tagChecks data + lanes data := by
  induction data with
  | leaf us xs =>
    simp only [tape,List.length_cons,List.length_append,payload_width,seed_width,
      nodes,Frames.headers,scriptCharge,lanes]
    omega
  | one c us gs ih =>
    simp only [tape,List.length_cons,List.length_append,payload_width,unary_width,
      nodes,Frames.headers,scriptCharge,lanes,ih]
    omega
  | two x y us gs ix iy =>
    simp only [tape,List.length_cons,List.length_append,payload_width,join_width,
      nodes,Frames.headers,scriptCharge,lanes,ix,iy]
    omega

/-- In addition to input reads, pay one input advance per bit
and one write plus one advance per supplied lane. The layout
selecting the port bank is still given. -/
def delivery (data : Script b w n m) := (tape data).length + 2*lanes data

theorem delivery_le (data : Script b w n m) : delivery data ≤ 3*(tape data).length := by
  have parts := partition_bits data
  unfold delivery
  omega

theorem delivery_run (o : Outline b k) (N : ℕ) (le : nodes (description n m o) ≤ N)
    (buf : Buffer ((k+1)+(k+1)) h n m) (tail : List Bool) :
    let data := description n m o
    let z := (execute b N (Spool.generate n m o tail).out buf).1.1.1.value
    z.rest = tail ∧ z.reads = (tape data).length ∧ delivery data ≤ 3*z.reads := by
  have ok := Frames.description_fits n m o
  have bits := (Spool.generate_spec n m o tail).1
  simp only [wordProduce_eq,write_eq] at bits
  simp only [execute_eq,Attach.execute_eq,IndexTape.result_eq]
  simp only [bits,
    OperandTape.execute_eq _ ok N le,observe_eq _ ok N le]
  exact ⟨rfl,rfl,delivery_le _⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.partition_bits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.delivery_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.delivery_run
