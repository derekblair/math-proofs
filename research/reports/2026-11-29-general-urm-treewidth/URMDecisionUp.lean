import URMDecisionDown

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
open Routing
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)

variable {n m : ℕ}

theorem drive_up (w : Bus (n+1)) (k : Bus (m+1)) (r : ℕ) (t b : List Bool)
    (j p : ℕ) (s xs : List Bool) (q d : Bus m) (x : Bus (m+1)) (e : Bill)
    (l : ℕ) (f g : List Bool) (long : m ≤ s.length) (len : xs.length = j) :
    let c := context w k r t b p
    drive ⟨marks j,f⟩ ⟨.up ⟨xs,g⟩,c,s,List.ofFn q,List.ofFn d,List.ofFn x,e,l⟩ =
      (walkUp (marks j) c s xs (List.ofFn q) (List.ofFn d) (List.ofFn x) e,
        l+j*(197*m+56)+3*(s.length+j)+6*m+4) := by
  induction j generalizing p s xs q d x e l f g with
  | zero =>
    simp only [show marks 0 = [] from rfl,drive,driveBits,stop,finish_eq,walkUp,
      List.length_ofFn]
    congr 1 <;> omega
  | succ j ih =>
    cases xs with
    | nil => simp at len
    | cons bit xs =>
      have step := (walkAttempt_spec w k r t b p s q d).1
      have next : m ≤ (Pulse.shift m s).2.length := by
        rw [shifted,List.length_cons]
        omega
      have hd : (bit::xs).headD false = bit := rfl
      simp only [marks_succ j,drive,driveBits,walkUp,round,prepare_eq w k r t b p s q d long,
        step,attempt_eq,decide_up,hd,List.tail_cons,creditIndex_eq,commit_eq,commitMasks_eq]
      unfold drive at ih
      rw [ih (long:=next) (len:=show xs.length = j from Nat.succ.inj len)]
      simp only [shifted,List.length_cons,Nat.succ_mul]
      congr 1 <;> omega

def rank (js : List Bool) (c : Context) (q d xs : List Bool) (e : Bill) :=
  let u := zeros js
  let a := start u.1.1
  drive ⟨a.1.1,[]⟩ ⟨.up ⟨xs,[]⟩,c,a.1.2,q,d,u.1.2,e,1+u.2+a.2⟩

def upPrice (m : ℕ) := 197*m*m+93*m+16

theorem rank_eq (w : Bus (n+1)) (k : Bus (m+1)) (r : ℕ) (t b : List Bool)
    (p : ℕ) (q d x : Bus m) (e : Bill) :
    let c := context w k r t b p
    rank (marks m) c (List.ofFn q) (List.ofFn d) (List.ofFn x) e =
      (walkRank (marks m) c (List.ofFn q) (List.ofFn d) (List.ofFn x) e,upPrice m) := by
  have size := marker_size m
  have long : m ≤ (Pulse.tape m 0).length := by omega
  simp only [rank,zeros_eq,start_eq,walkRank,walkCopy_eq,duplicate_eq,marker_eq,
    ← marks_succ m,fill_eq,← zero_bits]
  rw [drive_up w k r t b m p _ (List.ofFn x) q d (zero (m+1)) e _ _ _ long (List.length_ofFn x),size]
  congr 1
  unfold upPrice forkFee
  ring

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.drive_up
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.rank_eq
