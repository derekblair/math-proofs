import URMAttachFeed
import URMJobSpace

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused
open Linker JobTape KeyBits.Canon
variable {w h n m b : ℕ}

def initial : JobTape.Bank := ⟨⟨[false],2⟩,[],0⟩

/-- Push a normalized key as soon as the payload reader returns.
The two input tests charged by JobTape.deliver remain in the allowance. -/
def keyStep (p : JobTape.Bank) (u : Payload b) : JobTape.Bank :=
  let k := (TableTape.Tags.normalized u).value
  let a := Spool.put k.value (false::p.keys) (p.code.work+4)
  ⟨⟨p.code.bits,a.2⟩,a.1,p.gates+k.gates⟩

def jobStep (p : JobTape.Bank) (j : Linker.Task w h n m) : JobTape.Bank :=
  ⟨JobTape.pushTask j (JobTape.place p.code),p.keys,p.gates⟩

def credit (d : ℕ) (p : JobTape.Code) : JobTape.Code := ⟨p.bits,p.work+d⟩

theorem push_credit (j : Linker.Task w h n m) (p : JobTape.Code) (d : ℕ) :
    JobTape.pushTask j (credit d p) = credit d (JobTape.pushTask j p) := by
  induction j generalizing p with
  | use x => simp only [JobTape.pushTask,pushArg_eq,credit] <;> congr 1 <;> omega
  | skip e y => simp only [JobTape.pushTask,pushArg_eq,credit] <;> congr 1 <;> omega
  | times x j ih =>
    have eq : JobTape.pushArg false true x (credit d p) = credit d (JobTape.pushArg false true x p) := by
      simp only [pushArg_eq,credit] <;> congr 1 <;> omega
    rw [JobTape.pushTask,eq,ih,JobTape.pushTask]

theorem commute (p : JobTape.Bank) (u : Payload b) (j : Linker.Task w h n m) :
    jobStep (keyStep p u) j = keyStep (jobStep p j) u := by
  let d := 4+4*(TableTape.Tags.normalized u).value.value.length
  have eq : JobTape.place (keyStep p u).code = credit d (JobTape.place p.code) := by
    simp only [keyStep,Spool.put_eq,d,JobTape.place,credit]
    congr 1 <;> omega
  rw [jobStep,eq,push_credit]
  simp only [jobStep,keyStep,Spool.put_eq,credit,d,add_assoc]

theorem commute_keys (p : JobTape.Bank) (us : List (Payload b)) (j : Linker.Task w h n m) :
    jobStep (us.foldl keyStep p) j = us.foldl keyStep (jobStep p j) := by
  induction us generalizing p with
  | nil => rfl
  | cons u us ih => rw [List.foldl_cons,ih,commute,List.foldl_cons]

/-- The independent passes agree down to both bit stacks, the
normalization gates and the job charge, including repeated keys. -/
theorem split_feed (us : List (Payload b)) (js : List (Linker.Task w h n m))
    (p : JobTape.Bank) (len : js.length = us.length) :
    js.foldl jobStep (us.foldl keyStep p) = JobTape.feed us js p := by
  induction us generalizing js p with
  | nil => cases js with
    | nil => rfl
    | cons j js => simp at len
  | cons u us ih =>
    cases js with
    | nil => simp at len
    | cons j js =>
      rw [List.foldl_cons,List.foldl_cons,commute_keys,JobTape.feed]
      exact ih js (JobTape.deliver p u j) (Nat.succ.inj len)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.push_credit
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.commute
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.commute_keys
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.split_feed
