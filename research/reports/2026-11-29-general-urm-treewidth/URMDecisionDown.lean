import URMDecisionDrive

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
open Routing
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)

variable {n m : ℕ}

theorem drive_down (w : Bus (n+1)) (k : Bus (m+1)) (r : ℕ) (t b : List Bool)
    (j p : ℕ) (s : List Bool) (q d : Bus m) (x : Bus (m+1)) (e : Bill)
    (l : ℕ) (f : List Bool) (long : m ≤ s.length) :
    let c := context w k r t b p
    drive ⟨marks j,f⟩ ⟨.down,c,s,List.ofFn q,List.ofFn d,List.ofFn x,e,l⟩ =
      (walkDown (marks j) c s (List.ofFn q) (List.ofFn d) (List.ofFn x) e,
        l+j*(232*m+93)+3*(s.length+j)+6*m+7) := by
  induction j generalizing p s q d x e l f with
  | zero =>
    simp only [show marks 0 = [] from rfl,drive,driveBits,stop,finish_eq,walkDown,
      List.length_ofFn]
    congr 1 <;> omega
  | succ j ih =>
    have step := (walkAttempt_spec w k r t b p s q d).1
    have next : m ≤ (Pulse.shift m s).2.length := by
      rw [shifted,List.length_cons]
      omega
    simp only [marks_succ j,drive,driveBits,walkDown,round,prepare_eq w k r t b p s q d long,
      step,attempt_eq,decideWord,subtractIndex_eq,walkDebit_eq,debitIndex_eq,commit_eq,
      commitMasks_eq]
    unfold drive at ih
    rw [ih (long:=next)]
    simp only [shifted,List.length_cons,Nat.succ_mul]
    congr 1 <;> omega

def unrank (js : List Bool) (c : Context) (q d x : List Bool) (e : Bill) :=
  let a := start js
  drive ⟨a.1.1,[]⟩ ⟨.down,c,a.1.2,q,d,x,e,1+a.2⟩

def downPrice (m : ℕ) := 232*m*m+112*m+14

theorem unrank_eq (w : Bus (n+1)) (k : Bus (m+1)) (r : ℕ) (t b : List Bool)
    (p : ℕ) (q d : Bus m) (x : Bus (m+1)) (e : Bill) :
    let c := context w k r t b p
    unrank (marks m) c (List.ofFn q) (List.ofFn d) (List.ofFn x) e =
      (walkUnrank (marks m) c (List.ofFn q) (List.ofFn d) (List.ofFn x) e,downPrice m) := by
  have size := marker_size m
  have long : m ≤ (Pulse.tape m 0).length := by omega
  simp only [unrank,start_eq,walkUnrank,marker_eq]
  rw [drive_down w k r t b m p _ q d x e _ _ long,size]
  congr 1
  unfold downPrice
  ring

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.drive_down
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.unrank_eq
