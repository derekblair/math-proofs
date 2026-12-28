import URMHeadPick

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape
open Routing
variable {n m j : ℕ}

structure Access (n m : ℕ) where
  scan : Scan n m
  bank : List Bool
  stack : List Bool
  extra : ℕ

def sockets (n m : ℕ) := sweepFee n m (2+(n+1)) m
def pinFee (n m j : ℕ) := sockets n m + sweepFee n m (cellBits n m) j

/-- Start the register sweep with a new lock. A register hit
takes priority even if the socket sweep also found a hit. -/
def readPin (b s : List Bool) (x : PinWord n m j) : Access n m :=
  let e := pick (socketLayout n)
    (fun u => ⟨u.allowed,⟨u.weight,x.base.data.residue⟩⟩) x.base m x.edges b
  let z := pick (cellLayout n m) id e.scan.out.value j x.regs s
  ⟨⟨⟨z.scan.out.value,e.scan.out.gates+z.scan.out.gates⟩,e.scan.reads+z.scan.reads⟩,
    e.home,z.home,e.extra+z.extra⟩

theorem readPin_eq (b s : List Bool) (x : PinWord n m j) :
    readPin b s x = ⟨plug b s x,b,s,pinFee n m j⟩ := by
  simp only [readPin,pick_eq,plug,pinFee,sockets]

theorem pin_paid (b s : List Bool) (x : PinWord n m j) :
    pinFee n m j ≤ 12*(plug b s x).reads + 8*(plug b s x).out.gates := by
  let offer : Socket n → Cell n m := fun u => ⟨u.allowed,⟨u.weight,x.base.data.residue⟩⟩
  let e := sweep (socketLayout n) offer x.base m x.edges b
  have a := sweep_paid (socketLayout n) offer x.base m x.edges b (by omega)
  have c := sweep_paid (cellLayout n m) id e.out.value j x.regs s (by unfold cellBits; omega)
  apply (Nat.add_le_add a c).trans
  dsimp only [plug,e,offer]
  omega

def readSkip (b : List Bool) (x : PinWord n m j) : Pick n m :=
  let z := pick (socketLayout n) (fun u => ⟨u.required,x.base.data⟩) x.base m x.edges b
  let y := z.scan
  ⟨⟨⟨⟨Bool.xor y.out.value.live true,y.out.value.data⟩,y.out.gates+1⟩,y.reads⟩,z.home,z.extra⟩

theorem readSkip_eq (b : List Bool) (x : PinWord n m j) :
    readSkip b x = ⟨bypassScan b x,b,sockets n m⟩ := by
  simp only [readSkip,pick_eq,bypassScan,sockets]

theorem skip_paid (b : List Bool) (x : PinWord n m j) :
    sockets n m ≤ 12*(bypassScan b x).reads + 8*(bypassScan b x).out.gates := by
  have a := sweep_paid (socketLayout n) (fun u => ⟨u.required,x.base.data⟩)
    x.base m x.edges b (by omega)
  apply a.trans
  dsimp only [bypassScan]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.readPin_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.pin_paid
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.readSkip_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.skip_paid
