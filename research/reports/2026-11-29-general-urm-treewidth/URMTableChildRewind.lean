import URMTableChildTurn
import URMTableRawTotals

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Child
variable {b : ℕ} {α : Type}

def twice (cost : State b → ℕ) (us : List (State b)) := 2*(us.map cost).sum

theorem reverse_sum (cost : State b → ℕ) (us : List (State b)) :
    (us.reverse.map cost).sum = (us.map cost).sum := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    simp only [List.reverse_cons,List.map_append,List.sum_append,ih,
      List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,add_zero,add_comm]

def once (step : State b → α → α) (a : α) (xs : List Bool) (ok : Valid b xs)
    (s : List Bool) := move b step xs ok a (false::s) 0 0 0 0

theorem once_eq (step : State b → α → α) (a : α) (us : List (State b))
    (tail xs : List Bool) (ok : Valid b xs) (eq : xs = pack us ++ tail)
    (good : ∀ u ∈ us, Good u) (s : List Bool) :
    once step a xs ok s =
      ⟨⟨us.reverse.foldr step a,pack us.reverse ++ s,tail,2*(pack us).length,checks us⟩,
        (us.map Raw.gates).sum,(us.map Raw.carries).sum⟩ := by
  simpa only [once,List.append_nil,zero_add] using
    move_eq step us tail xs ok eq good a [] s 0 0 0 0

def forward (b : ℕ) (xs : List Bool) (ok : Valid b xs) :=
  once (fun _ a => a) () xs ok []

theorem forward_valid (b : ℕ) (xs : List Bool) (ok : Valid b xs) :
    Valid b (forward b xs ok).value.tape := by
  have witness := ok
  obtain ⟨us,tail,eq,good⟩ := witness
  have h := once_eq (fun _ a => a) () us tail xs ok eq good []
  exact ⟨us.reverse,[],congrArg Pass.tape (congrArg Raw.Meter.value h),
    fun u hu => good u (List.mem_reverse.mp hu)⟩

/-- Apply the action only on the return pass. Reuse the actual suffix
from the outward pass and charge every adder in both directions. -/
def scan (step : State b → α → α) (a : α) (xs : List Bool) (ok : Valid b xs) :
    Raw.Meter (Tally (α × List Bool)) :=
  let r := forward b xs ok
  let z := once step a r.value.tape (forward_valid b xs ok) r.value.rest
  ⟨⟨(z.value.value,z.value.tape),0,r.value.traffic+z.value.traffic,
    r.value.control+z.value.control⟩,r.gates+z.gates,r.tests+z.tests⟩

theorem scan_eq (step : State b → α → α) (a : α) (us : List (State b))
    (tail xs : List Bool) (ok : Valid b xs) (eq : xs = pack us ++ tail)
    (good : ∀ u ∈ us, Good u) :
    scan step a xs ok =
      ⟨⟨(us.foldr step a,xs),0,4*(pack us).length,2*checks us⟩,
        twice Raw.gates us,twice Raw.carries us⟩ := by
  let r := forward b xs ok
  have first : r = ⟨⟨us.reverse.foldr (fun _ x => x) (),pack us.reverse ++ [],tail,
      2*(pack us).length,checks us⟩,(us.map Raw.gates).sum,(us.map Raw.carries).sum⟩ :=
    once_eq (fun _ a => a) () us tail xs ok eq good []
  have second := once_eq step a us.reverse [] r.value.tape (forward_valid b xs ok)
    (congrArg Pass.tape (congrArg Raw.Meter.value first))
    (fun u hu => good u (List.mem_reverse.mp hu)) r.value.rest
  let z := once step a r.value.tape (forward_valid b xs ok) r.value.rest
  change Raw.Meter.mk (Tally.mk (z.value.value,z.value.tape) 0
    (r.value.traffic+z.value.traffic) (r.value.control+z.value.control))
    (r.gates+z.gates) (r.tests+z.tests) = _
  unfold z
  rw [second,first]
  obtain ⟨bits,tests⟩ := reverse_prices us
  simp only [List.reverse_reverse,bits,tests,← eq,reverse_sum,twice,two_mul]
  congr 2 <;> omega

theorem scan_control (step : State b → α → α) (a : α) (us : List (State b))
    (tail xs : List Bool) (ok : Valid b xs) (eq : xs = pack us ++ tail)
    (good : ∀ u ∈ us, Good u) :
    let z := scan step a xs ok
    z.value.control + z.tests = 2*((pack us).length+us.length) := by
  simp only [scan_eq step a us tail xs ok eq good,twice,← mul_add,Raw.controls]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Child
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Child.reverse_sum
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Child.once_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Child.forward_valid
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Child.scan_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Child.scan_control
