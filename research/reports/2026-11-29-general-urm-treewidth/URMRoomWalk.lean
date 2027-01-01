import URMRoomCall
import URMSieveWalk

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (Pack linked size cells)

open Routing Decision
open Memory.Frame (marks marks_succ)
variable {n m r : ℕ}

def localCall (n r : ℕ) : Decision.Machine m → Prop
  | .check bs t input force _ _ _ _ =>
    let u := walkScreen bs input force
    if u.check.bad then True else initialCall n m r u.info t u.check.bank
  | .walk _ _ h v =>
    match getBit h with
    | none => True
    | some _ => roundCall n m r v.ctx v.marker v.force v.permit
  | _ => True

/-- A predicate on the deterministic execution. No external list
of probe words or banks is quantified over. -/
def throughout (n r : ℕ) (x : Decision.Machine m) : Prop :=
  match go : Decision.step x with
  | none => True
  | some (_,y) => localCall n r x ∧ throughout n r y
termination_by (Decision.level x,leftToRead x)
decreasing_by
  change Prod.Lex (· < ·) (· < ·) (Decision.level y,leftToRead y) (Decision.level x,leftToRead x)
  rcases Decision.step_lt go with lt | ⟨eq,lt⟩
  · apply Prod.Lex.left
    exact lt
  · rw [eq]
    apply Prod.Lex.right
    exact lt

theorem halt (z : Account) : throughout n r (Decision.Machine.halt (m:=m) z) := by
  rw [throughout]
  simp only [Decision.step]

theorem walk (w : Bus (n+1)) (k : Bus (m+1)) (t b : List Bool)
    (out : List Bool) (fee j p : ℕ) (s : List Bool) (q d : Bus m) (e : Bill)
    (l : ℕ) (f x : List Bool) (dir : Decision.Path) (long : m ≤ s.length)
    (tc : t.length = tapeBits n m r) :
    throughout n r (Decision.Machine.walk (m:=m) out fee ⟨marks j,f⟩
        ⟨dir,context w k r t b p,s,List.ofFn q,List.ofFn d,x,e,l⟩) := by
  induction j generalizing p s q d e l f x dir with
  | zero =>
    rw [throughout]
    simp only [Decision.step,localCall,show marks 0 = [] from rfl,getBit,halt,and_self]
  | succ j ih =>
    have next : m ≤ (Pulse.shift m s).2.length := by
      rw [shifted,List.length_cons]
      omega
    have probe := (walkAttempt_spec w k r t b p s q d).1
    rw [throughout]
    simp only [Decision.step,localCall,marks_succ j,getBit]
    refine ⟨round_ok w k t b p s q d tc,?_⟩
    simp only [Decision.round,Decision.prepare_eq w k r t b p s q d long,probe,attempt_eq,
      Decision.commit_eq,commitMasks_eq]
    apply ih (p:=p+probeReserve n m r) (s:=(Pulse.shift m s).2) (f:=true::f)
    exact next

theorem installed (w : Bus (n+1)) (k : Bus (m+1)) (t b out : List Bool)
    (p fee : ℕ) (q d : Bus m) (e : Bill) (a : Request)
    (tc : t.length = tapeBits n m r) :
    let u := install (marks m) (List.ofFn q) (List.ofFn d) ⟨out,context w k r t b p⟩ e a
    throughout n r (Decision.Machine.walk (m:=m) out fee u.1 u.2) := by
  have size := marker_size m
  have long : m ≤ (Pulse.tape m 0).length := by omega
  cases a <;> simp only [install,zeros_eq,Decision.start_eq] <;>
    exact walk w k t b out fee m p _ q d e _ _ _ _ long tc

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.halt
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.walk
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.installed
