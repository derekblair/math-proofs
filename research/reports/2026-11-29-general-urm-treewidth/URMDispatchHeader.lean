import URMDispatchSuffix
import URMFusedPayload

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch
open KeyBits KeyBits.Canon Linker.Template Stream Stream.Marks
variable {b : ℕ}

/-- In the description the marks are on scratch. Their positions,
not the values of either dimension, control the number of calls. -/
def onMarks (b : ℕ) : List Bool → List Bool → ℕ
  | [], _ => 0
  | false::_, _ => 0
  | true::l, s =>
    let a := Raw.routeRow b s
    a.2 + onMarks b l a.1.value.rest

theorem onMarks_eq (b j : ℕ) (l s : List Bool) :
    onMarks b (tag j l) s = j*(2*Forest.depth b) := by
  induction j generalizing s with
  | zero => simp only [tag,onMarks,zero_mul]
  | succ j ih =>
    simp only [tag,onMarks,Raw.routeRow_eq,ih,Nat.succ_mul,add_comm]

def header (b : ℕ) (l r s : List Bool) :=
  let a := Marks.Head.fill s (false::l) r.tail
  onMarks b a.1.1.value a.1.1.rest

theorem header_eq (us : List (Payload b)) (l r tail : List Bool) :
    header b l r ((series (payloadField b)).write us ++ tail) =
      us.length*(2*Forest.depth b) := by
  have h := Marks.save_tag us.length (us.flatMap (payloadField b).write) tail 0 l
  simp only [zero_add,tag] at h
  simp only [header,Marks.Head.fill_eq,series,h,onMarks_eq]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch.onMarks_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch.header_eq
