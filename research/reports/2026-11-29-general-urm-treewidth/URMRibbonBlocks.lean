import URMRibbonCycle

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
open Routing
open Memory.Frame (marks marks_succ)

def runBlocks (n m : ℕ) : List Bool → Machine → Machine
  | [], u => u
  | _::xs, u => runBlocks n m xs (advanceOne n m u)

theorem blocks_eq (n m r j : ℕ) (s : HeadTape.Stage) (i : ℕ) :
    runBlocks n m (marks r) ⟨s,control n m j,i⟩ =
      ⟨Serial.drive n m r j s,control n m (j+r),i+r⟩ := by
  induction r generalizing j s i with
  | zero => rfl
  | succ r ih =>
    rw [marks_succ r,runBlocks,advance_eq,ih,Serial.drive]
    rw [show j+1+r = j+r.succ by omega,show i+1+r = i+r.succ by omega]

structure Kit where
  cell : List Bool
  edges : List Bool
  socket : List Bool
  steps : List Bool

def kit (n m r : ℕ) : Kit :=
  ⟨marks (cellBits n m),marks m,marks (2+(n+1)),marks r⟩

def startBlocks (n m : ℕ) (u : Kit) (t b : List Bool) :=
  runBlocks n m u.steps ⟨⟨⟨[],t,0,0,0⟩,b,[],0⟩,⟨⟨u.cell,u.edges,[]⟩,u.socket⟩,0⟩

theorem start_eq (n m r : ℕ) (t b : List Bool) :
    startBlocks n m (kit n m r) t b =
      ⟨Serial.execute n m r t b,control n m r,r⟩ := by
  have h := blocks_eq n m r 0 ⟨⟨[],t,0,0,0⟩,b,[],0⟩ 0
  simp only [zero_add] at h
  exact h

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.blocks_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.start_eq
