import URMSpindleSplitTarget

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle
open Forest.Stream.Returns (Head putBit getBit)
open Routing
open Memory.Frame (marks)
open Raw

/-- The first projection has the same accounting as boot.
The second counts just the terminal fork, extraction and drains. -/
def bootHeads (u : Sizes) (t b k : List Bool) (p : ℕ) : Boot × ℕ :=
  let x := Extent.recover u.exponent u.recoverEdges t
  let y := playBits ⟨u.cell,u.edges,u.socket,x.steps⟩ x.code b
  let z := targetHeads ⟨y.next.socket,[]⟩ ⟨y.bits,[]⟩
  let s : Supply := ⟨renewSocket y.next z.timer.live,u.bank,y.code,y.bank,p+allowance y⟩
  (⟨z.answer.live,⟨z.key.live,k,s⟩⟩,z.work)

theorem bootHeads_eq (u : Sizes) (t b k : List Bool) (p : ℕ) :
    (bootHeads u t b k p).1 = boot u t b k p := by
  let x := Extent.recover u.exponent u.recoverEdges t
  let y := playBits ⟨u.cell,u.edges,u.socket,x.steps⟩ x.code b
  obtain ⟨ans,val,timer,_⟩ := targetHeads_spec ⟨y.next.socket,[]⟩ ⟨y.bits,[]⟩
  simp only [bootHeads,boot,duplicate_eq]
  unfold y x at ans val timer
  rw [ans,val,timer]

theorem bootHeads_le {n m r : ℕ} (t b k : List Bool) (p : ℕ)
    (len : t.length = tapeBits n m r) :
    (bootHeads (sizes n m) t b k p).2 ≤
      forkFee (cellBits n m)+splitFee (2+(n+1))+(3*cellBits n m+2) := by
  have u : Kit.mk (marks (cellBits n m)) (marks m) (marks (2+(n+1))) (marks r) =
      kit n m r := rfl
  simp only [bootHeads,sizes,Extent.recover_eq t len,u,playBits_eq,socket_eq,output_eq]
  exact targetHeads_le _

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.bootHeads_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.bootHeads_le
