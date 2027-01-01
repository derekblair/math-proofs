import URMStorageWalkStage

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
open Routing
open Memory.Frame (marks marks_succ)
variable {n m : ℕ}

def walkDebit (x y : List Bool) : List Bool × Bool :=
  let a := walkCopy x
  let b := sumPass id (fun z => Bool.xor z true) 1 a.made y true
  ((Serial.choose b.carry b.bits a.kept).bits,b.carry)

theorem walkDebit_eq (x y : List Bool) : walkDebit x y = debitIndex x y := by
  simp only [walkDebit,walkCopy_eq,debitIndex]

/-- Thread an independent counter through the tail calls. The
decision bit is computed from this execution's count. -/
def walkDown :
    List Bool → Context → List Bool → List Bool → List Bool → List Bool → Bill → Walk × Bill
  | [], c, s, q, _, _, e => (⟨q,c.tapes.paid,walkDrain s⟩,e)
  | _::js, c, s, q, d, x, e =>
    let u := walkAttempt c s q d
    let z := walkDebit x u.1.reply.count
    let v := commitMasks u.1.pending z.2
    walkDown js u.1.reply.next u.1.markerTape v.1 v.2 z.1 (e.add u.2)

theorem walkDown_spec (w : Bus (n+1)) (k : Bus (m+1)) (r : ℕ) (t b : List Bool)
    (j p : ℕ) (s : List Bool) (q d : Bus m) (x : Bus (m+1)) (e : Bill) (ok : covered e p) :
    let c := context w k r t b p
    let z := walkDown (marks j) c s (List.ofFn q) (List.ofFn d) (List.ofFn x) e
    z.1 = unrankLoop (marks j) c s (List.ofFn q) (List.ofFn d) (List.ofFn x) ∧
      covered z.2 z.1.paid := by
  induction j generalizing p s q d x e with
  | zero =>
    refine ⟨?_,ok⟩
    simp only [show marks 0 = [] from rfl,walkDown,unrankLoop,walkDrain_eq]
  | succ j ih =>
    let u := Pulse.shift m s
    let a := query n m r t b w k q (Pulse.clearAt u.1 d)
    let y := balance x a.out.value
    let z := Pulse.update u.1 y.value.2 q d (Pulse.clearAt u.1 d)
    have step := walkAttempt_spec w k r t b p s q d
    have h := ih (p+probeReserve n m r) u.2 z.value.1 z.value.2 y.value.1 _
      (cover_add ok step.2)
    simp only [marks_succ j,walkDown,unrankLoop,step.1,attempt_eq,walkDebit_eq,
      debitIndex_eq,commitMasks_eq]
    exact h

def walkUnrank (js : List Bool) (c : Context) (q d x : List Bool) (e : Bill) :=
  let h := marker js
  walkDown h.1 c h.2 q d x e

theorem walkUnrank_spec (w : Bus (n+1)) (k : Bus (m+1)) (r : ℕ) (t b : List Bool)
    (p : ℕ) (q d : Bus m) (x : Bus (m+1)) (e : Bill) (ok : covered e p) :
    let c := context w k r t b p
    let z := walkUnrank (marks m) c (List.ofFn q) (List.ofFn d) (List.ofFn x) e
    z.1 = unrankBits (marks m) c (List.ofFn q) (List.ofFn d) (List.ofFn x) ∧
      covered z.2 z.1.paid := by
  simp only [walkUnrank,unrankBits,marker_eq]
  exact walkDown_spec w k r t b m p (Pulse.tape m 0) q d x e ok

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.walkDebit_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.walkDown_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.walkUnrank_spec
