import TerminalMain
namespace TripodTerminal

def unitFlux (i : Nat) : Flux :=
 let b := (1 : UInt64) <<< (i%64).toUInt64
 ⟨if i/64==0 then b else 0, if i/64==1 then b else 0,
  if i/64==2 then b else 0, if i/64==3 then b else 0⟩

-- Literal scatter from two parity-restored five-bit columns.
def directPoint (p : Array Nat) (i : Nat) : Nat := Id.run do
  let a := i/16
  let b := i%16
  let a5 := a + (if odd a then 16 else 0)
  let b5 := b + (if odd b then 0 else 16)
  let mut x := 0
  let mut y := 0
  for j in [0:5] do
    let k := p[j]!
    if k<4 then
      if (a5 / 2^j) % 2 = 1 then x := x + 2^k
      if (b5 / 2^j) % 2 = 1 then y := y + 2^k
  return 16*x+y

def decoderSanity : Bool :=
  perms.all fun p =>
    let m := mkMove p
    (Array.range 256).all fun i => m.flux (unitFlux i) == unitFlux (directPoint p i)

def cutPackSanity : Bool :=
  (Array.range 16).all fun i =>
     (Array.range 18).all fun c =>
       let a : Array UInt8 := (Array.replicate 16 0).set! i c.toUInt8
       (Array.range 16).all fun j => (pack a).get j == a[j]!

def cutSwapSanity : Bool :=
  (Array.range 18).all fun i =>
    let val := cuts[i]!
    let ans := cuts[(swaps[i]!).toNat]!
    (val.map fun (a,b) => (b,a)).all ans.contains &&
      ans.all (val.map fun (a,b) => (b,a)).contains

end TripodTerminal

def main : IO Unit := do
  unless TripodTerminal.decoderSanity do throw (IO.userError "permutation scatter mismatch")
  unless TripodTerminal.cutPackSanity do throw (IO.userError "cut packing mismatch")
  unless TripodTerminal.cutSwapSanity do throw (IO.userError "cut pair swap mismatch")
  IO.println "PASS 30720 literal parity scatter positions; 4608 cut packing positions; 18 literal swapped cuts"
