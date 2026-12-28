import URMFusedFold
import URMFusedBank
import URMAttachSeeds

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused
open Linker JobTape
variable {w h n m : ℕ}

def keySink (b : ℕ) : Sink (Marks.Head.payloads b) Bank :=
  batchSink (atom (Marks.Head.direct (Marks.payloadReader b) (fun _ => rfl)) keyStep)

theorem keys_eq (b : ℕ) (us : List (KeyBits.Canon.Payload b)) (p : Bank) :
    (keySink b).send p us = us.foldl keyStep p := rfl

/-- Cost is an observation, never a loop bound. -/
structure Loaded where
  bank : Bank
  cost : ℕ

abbrev Wrap (w h n m : ℕ) := Linker.Task w h n m → Linker.Task w h n m

def sendSeed (wrap : Wrap w h n m) (p : Loaded) (x : Seed w n m) : Loaded :=
  ⟨jobStep p.bank (wrap (startTask h x)),p.cost+4⟩

def seedSink (wrap : Wrap w h n m) : Sink (Marks.Head.actions w n m) Loaded :=
  frame (fun p : Loaded => p) (fun p => (⟨p.bank,p.cost+1⟩ : Loaded))
    (fun _ => batchSink (atom (Marks.Head.direct (Marks.action w n m) (fun _ => rfl))
      (sendSeed wrap))) (fun _ z => z)

theorem send_eq (wrap : Wrap w h n m) (xs : List (Seed w n m)) (p : Loaded) :
    xs.foldl (sendSeed wrap) p =
      ⟨((xs.map (startTask h)).map wrap).foldl jobStep p.bank,p.cost+4*xs.length⟩ := by
  induction xs generalizing p with
  | nil => cases p <;> simp
  | cons x xs ih =>
    simp only [List.foldl_cons,ih,sendSeed,List.map_cons,List.length_cons]
    congr 1 <;> omega

theorem seed_eq (wrap : Wrap w h n m) (xs : List (Seed w n m)) (p : Loaded) :
    (seedSink wrap).send p xs =
      ⟨((xs.map (startTask h)).map wrap).foldl jobStep p.bank,p.cost+Attach.seedCost xs⟩ := by
  change xs.foldl (sendSeed wrap) ⟨p.bank,p.cost+1⟩ = _
  rw [send_eq,Attach.seedCost,← add_assoc]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.keys_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.send_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.seed_eq
