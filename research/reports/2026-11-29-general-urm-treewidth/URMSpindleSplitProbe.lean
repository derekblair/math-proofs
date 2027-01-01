import URMSpindleSplit

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle
open Forest.Stream.Returns (Head putBit getBit)
open Routing
open Memory.Frame (marks)
open Raw

/-- The extra meter counts the score split and two retention
forks. Filtering, bank release and the play have separate charges. -/
def probeHeads (c : Context) (q d : List Bool) : ReplyBits × ℕ :=
  let s := c.tapes
  let a := patchBits s.timers.socket s.bankTimer s.bank q d
  let y := playBits (renewSocket s.timers a.socket) s.code a.bits
  let u := scoreHeads ⟨y.next.socket,[]⟩ ⟨y.bits,[]⟩
  let w := copyHead ⟨c.objective,[]⟩ [] [] []
  let k := copyHead ⟨c.selector,[]⟩ [] [] []
  let z := filterCore w.made.live k.made.live (strips u.output)
  let p := s.paid+(allowance y+64*(a.reads+1))
  let t : Supply := ⟨renewSocket y.next u.socket.live,a.timer,y.code,a.original,p⟩
  (⟨z.bits,⟨w.kept.live,k.kept.live,t⟩,clearTape y.bank⟩,u.work+w.work+k.work)

theorem probeHeads_eq (c : Context) (q d : List Bool) :
    (probeHeads c q d).1 = probeBits c q d := by
  let s := c.tapes
  let a := patchBits s.timers.socket s.bankTimer s.bank q d
  let y := playBits (renewSocket s.timers a.socket) s.code a.bits
  obtain ⟨timer,out,_⟩ := scoreHeads_spec ⟨y.next.socket,[]⟩ ⟨y.bits,[]⟩
  obtain ⟨back,w,_⟩ := copyHead_eq ⟨c.objective,[]⟩ [] [] []
  obtain ⟨same,k,_⟩ := copyHead_eq ⟨c.selector,[]⟩ [] [] []
  unfold y a s at timer out
  simp only [probeHeads,probeBits,duplicate_eq,timer,out,back,w,same,k]

theorem probeHeads_le {n m : ℕ} (w : Bus (n+1)) (k : Bus (m+1))
    (r : ℕ) (t b : List Bool) (p : ℕ) (q d : Bus m) :
    (probeHeads (context w k r t b p) (List.ofFn q) (List.ofFn d)).2 ≤
      splitFee (2+(n+1))+forkFee (n+1)+forkFee (m+1) := by
  have charge (s x : List Bool) : (scoreHeads ⟨s,[]⟩ ⟨x,[]⟩).work ≤ splitFee s.length :=
    (scoreHeads_spec ⟨s,[]⟩ ⟨x,[]⟩).2.2.2.2.2.1
  have price (xs : List Bool) :
      (copyHead ⟨xs,[]⟩ [] [] []).work = forkFee xs.length :=
    (copyHead_eq ⟨xs,[]⟩ [] [] []).2.2
  simp only [probeHeads,context,ready,socket_eq,patchBits_eq,patch_eq,renew_eq,
    playBits_eq,price,List.length_ofFn]
  have h (xs : List Bool) :
      (scoreHeads ⟨marks (2+(n+1)),[]⟩ ⟨xs,[]⟩).work ≤ splitFee (2+(n+1)) := by
    simpa only [Extent.marks_length] using charge (marks (2+(n+1))) xs
  exact Nat.add_le_add_right (Nat.add_le_add_right (h _) _) _

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.probeHeads_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.probeHeads_le
