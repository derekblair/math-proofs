import URMAttachFeed
import URMJobSpace

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused
open Linker JobTape KeyBits.Canon
variable {w h n m b : ℕ}

def initial : Bank := ⟨⟨[false],2⟩,[],0⟩

/-- Push a normalized key as soon as the payload reader returns.
The two input tests charged by deliver remain in the allowance. -/
def keyStep (p : Bank) (u : Payload b) : Bank :=
  let k := (TableTape.Tags.normalized u).value
  let a := Spool.put k.value (false::p.keys) (p.code.work+4)
  ⟨⟨p.code.bits,a.2⟩,a.1,p.gates+k.gates⟩

def jobStep (p : Bank) (j : Linker.Task w h n m) : Bank :=
  ⟨pushTask j (place p.code),p.keys,p.gates⟩

def credit (d : ℕ) (p : Code) : Code := ⟨p.bits,p.work+d⟩

theorem push_credit (j : Linker.Task w h n m) (p : Code) (d : ℕ) :
    pushTask j (credit d p) = credit d (pushTask j p) := by
  induction j generalizing p with
  | use x => simp only [pushTask,pushArg_eq,credit] <;> congr 1 <;> omega
  | skip e y => simp only [pushTask,pushArg_eq,credit] <;> congr 1 <;> omega
  | times x j ih =>
    have eq : pushArg false true x (credit d p) = credit d (pushArg false true x p) := by
      simp only [pushArg_eq,credit] <;> congr 1 <;> omega
    rw [pushTask,eq,ih,pushTask]

theorem commute (p : Bank) (u : Payload b) (j : Linker.Task w h n m) :
    jobStep (keyStep p u) j = keyStep (jobStep p j) u := by
  let d := 4+4*(TableTape.Tags.normalized u).value.value.length
  have eq : place (keyStep p u).code = credit d (place p.code) := by
    simp only [keyStep,Spool.put_eq,d,place,credit]
    congr 1 <;> omega
  rw [jobStep,eq,push_credit]
  simp only [jobStep,keyStep,Spool.put_eq,credit,d,add_assoc]

theorem commute_keys (p : Bank) (us : List (Payload b)) (j : Linker.Task w h n m) :
    jobStep (us.foldl keyStep p) j = us.foldl keyStep (jobStep p j) := by
  induction us generalizing p with
  | nil => rfl
  | cons u us ih => rw [List.foldl_cons,ih,commute,List.foldl_cons]

/-- The independent passes agree down to both bit stacks, the
normalization gates and the job charge, including repeated keys. -/
theorem split_feed (us : List (Payload b)) (js : List (Linker.Task w h n m))
    (p : Bank) (len : js.length = us.length) :
    js.foldl jobStep (us.foldl keyStep p) = feed us js p := by
  induction us generalizing js p with
  | nil => cases js with
    | nil => rfl
    | cons j js => simp at len
  | cons u us ih =>
    cases js with
    | nil => simp at len
    | cons j js =>
      rw [List.foldl_cons,List.foldl_cons,commute_keys,feed]
      exact ih js (deliver p u j) (Nat.succ.inj len)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.push_credit
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.commute
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.commute_keys
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.split_feed
