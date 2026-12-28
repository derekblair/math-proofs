import URMStorageLedgerEnd

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
open Routing
open Memory.Frame (marks marks_succ)
variable {n m : ℕ}

/-- Supply copies for the bank, masks and decision words. -/
def walkCopy (xs : List Bool) :=
  portCopy xs

theorem walkCopy_eq (xs : List Bool) : walkCopy xs = duplicate xs :=
  portCopy_eq xs

def walkDrain (xs : List Bool) := (Decision.DrainStep.emptyHead ⟨xs,[]⟩).1.live

theorem walkDrain_eq (xs : List Bool) : walkDrain xs = clearTape xs := by
  rw [walkDrain,Decision.DrainStep.emptyHead_eq]
  exact (Spindle.drain_eq ⟨xs,[]⟩).1.trans (clear_eq xs).symm

def walkLoad (u b q : List Bool) : FileRead :=
  let a := walkCopy q
  let v := Spindle.load ⟨u,[]⟩ ⟨b,[]⟩ [] [] [] [] []
  let z := Spindle.replay ⟨a.made,[]⟩ v ⟨[],[]⟩
  ⟨z.2.2.live,z.2.1.field.source.live,z.2.1.field.timer.live,a.kept,a.extra+z.2.1.work⟩

theorem walkLoad_eq (u b q : List Bool) : walkLoad u b q = loadBank u b q := by
  simp only [walkLoad,walkCopy_eq,loadBank]

/-- Retain the actual load counter beside the returned bank. The
copy back and final drain use the padded length, even on short input. -/
def bankWork (x : FileRead) :=
  let h := x.data.length
  x.work+5*h+(3*h+1)

theorem bankWork_le (n : ℕ) (b : List Bool) (q : Bus m) :
    bankWork (loadBank (marks (2+(n+1))) b (List.ofFn q)) ≤ 64*(bankSize n m+1) := by
  have data := (loadBank_spec (2+(n+1)) b (List.ofFn q)).1
  rw [List.length_ofFn] at data
  simp only [bankWork,data,List.length_ofFn]
  exact loadBank_cost n m b q

def conditionRead (timer d : List Bool) (x : FileRead) : Patched :=
  let a := updateBank x.mask d x.timer ⟨x.data,[],0,0⟩
  let y := HeadTape.restore a.1.saved [] a.1.work
  ⟨y.1,x.original,a.2,timer,x.data.length,a.1.gates⟩

/-- Extract and retain the objective and selector on physical
heads. Their fees belong to the separate local allowance. -/
def filteredReply (c : Context) (a : Patched) (y : PlayedBits) (released : List Bool) :
    ReplyBits × ℕ :=
  let u := Spindle.scoreHeads ⟨y.next.socket,[]⟩ ⟨y.bits,[]⟩
  let w := Spindle.copyHead ⟨c.objective,[]⟩ [] [] []
  let k := Spindle.copyHead ⟨c.selector,[]⟩ [] [] []
  let z := filterCore w.made.live k.made.live (Spindle.strips u.output)
  let p := c.tapes.paid+(allowance y+64*(a.reads+1))
  let t : Supply := ⟨renewSocket y.next u.socket.live,a.timer,y.code,a.original,p⟩
  (⟨z.bits,⟨w.kept.live,k.kept.live,t⟩,released⟩,u.work+w.work+k.work)

/-- One load and one play. The first projection carries the
original allowance and the second accounts for the work done. -/
def walkProbe (c : Context) (q d : List Bool) : ReplyBits × Bill :=
  let s := c.tapes
  let x := walkLoad s.timers.socket s.bank q
  let a := conditionRead s.bankTimer d x
  let y := measuredPlay (renewSocket s.timers a.socket) s.code a.bits
  let z := filteredReply c a y.1 (walkDrain y.1.bank)
  (z.1,⟨y.2.storage+bankWork x,y.2.ports+z.2⟩)

theorem walkProbe_spec (w : Bus (n+1)) (k : Bus (m+1)) (r : ℕ) (t b : List Bool)
    (p : ℕ) (q d : Bus m) :
    let c := context w k r t b p
    let z := walkProbe c (List.ofFn q) (List.ofFn d)
    z.1 = probeBits c (List.ofFn q) (List.ofFn d) ∧ covered z.2 (probeReserve n m r) := by
  let c := context w k r t b p
  let x := loadBank (marks (2+(n+1))) b (List.ofFn q)
  let a := patchBits (marks (2+(n+1))) (marks (bankSize n m)) b (List.ofFn q) (List.ofFn d)
  let u := renewSocket (kit n m r) a.socket
  have clock : u = kit n m r := by
    simp only [u,a,patchBits_eq,patch_eq,renew_eq]
  dsimp only
  rw [← Spindle.probeHeads_eq]
  simp only [walkProbe,walkLoad_eq,walkDrain_eq]
  let f := fun y : PlayedBits => filteredReply c a y (clearTape y.bank)
  change (f (measuredPlay u t a.bits).1).1 = (f (playBits u t a.bits)).1 ∧
    covered ⟨(measuredPlay u t a.bits).2.storage+bankWork x,
      (measuredPlay u t a.bits).2.ports+(f (measuredPlay u t a.bits).1).2⟩ (probeReserve n m r)
  obtain ⟨out,files,ports⟩ := measuredPlay_spec n m r t a.bits
  have endFee : (f (playBits u t a.bits)).2 ≤
      splitFee (2+(n+1))+forkFee (n+1)+forkFee (m+1) :=
    Spindle.probeHeads_le w k r t b p q d
  rw [clock] at endFee ⊢
  rw [out]
  exact ⟨rfl,cover_probe files ports (bankWork_le n b q) endFee⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.bankWork_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.walkCopy_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.walkDrain_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.walkLoad_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.walkProbe_spec
