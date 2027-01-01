import URMSieveReply
import URMSievePlay

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve
open Forest.Stream.Returns (Head putBit getBit)

open Routing
open Memory.Frame (marks)

variable {n m : ℕ}

/-- Mill.onPlay is a sum over the play's deck states. Like the
other ledgers, it does not control the play or the returned count. -/
def probe (c : Context) (q d : List Bool) : (ReplyBits × Bill) × ℕ :=
  let s := c.tapes
  let x := walkLoad s.timers.socket s.bank q
  let a := conditionRead s.bankTimer d x
  let u := renewSocket s.timers a.socket
  let both := play u s.code a.bits
  let y := both.1
  let z := respond c a y.1 (walkDrain y.1.bank)
  ((z.1.1,⟨y.2.storage+bankWork x,y.2.ports+z.1.2⟩),both.2+z.2)

def perProbe (n m r : ℕ) := r*Mill.coreCost n m+cost n m

theorem probe_eq (w : Bus (n+1)) (k : Bus (m+1)) (r : ℕ) (t b : List Bool)
    (p : ℕ) (q d : Bus m) :
    let c := context w k r t b p
    probe c (List.ofFn q) (List.ofFn d) =
      (walkProbe c (List.ofFn q) (List.ofFn d),perProbe n m r) := by
  intro c
  let s := c.tapes
  let x := walkLoad s.timers.socket s.bank (List.ofFn q)
  let a := conditionRead s.bankTimer (List.ofFn d) x
  let u := renewSocket s.timers a.socket
  have clock : u = kit n m r := by
    unfold u a x
    rw [walkLoad_eq]
    change renewSocket (kit n m r)
      (patchBits (marks (2+(n+1))) (marks (bankSize n m)) b (List.ofFn q) (List.ofFn d)).socket =
        kit n m r
    simp only [patchBits_eq,patch_eq,renew_eq]
  let join := fun (y : PlayedBits × Bill) (z : ReplyBits × ℕ) =>
    (z.1,Bill.mk (y.2.storage+bankWork x) (y.2.ports+z.2))
  let y := fun h : Kit => measuredPlay h t a.bits
  let f := fun h : Kit => walkDrain (y h).1.bank
  simp only [probe,play_eq]
  change (join (y u) (respond c a (y u).1 (f u)).1,
      Mill.onPlay u t a.bits+(respond c a (y u).1 (f u)).2) =
    (join (y u) (filteredReply c a (y u).1 (f u)),perProbe n m r)
  have h : respond c a (y (kit n m r)).1 (f (kit n m r)) =
      (filteredReply c a (y (kit n m r)).1 (f (kit n m r)),cost n m) :=
    respond_play w k r t b p a a.bits _
  rw [clock,h,Mill.play_cost] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.probe_eq
