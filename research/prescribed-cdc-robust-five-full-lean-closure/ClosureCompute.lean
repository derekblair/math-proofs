import TerminalMain
namespace TripodClosure
open TripodTerminal

instance : Hashable Flux where
  hash f := mixHash (mixHash f.a f.b) (mixHash f.c f.d)

def zero : Flux := ⟨0,0,0,0⟩
def full : Flux := ⟨~~~0,~~~0,~~~0,~~~0⟩
def orFlux (x y : Flux) : Flux :=
  ⟨x.a ||| y.a, x.b ||| y.b, x.c ||| y.c, x.d ||| y.d⟩
def row (f : Flux) (i : Nat) : UInt16 :=
  let x := if i < 4 then f.a else if i < 8 then f.b else if i < 12 then f.c else f.d
  (x >>> (16*(i%4)).toUInt64).toUInt16
def addRow' (f : Flux) (i : Nat) (q : UInt16) : Flux :=
  let z := q.toUInt64 <<< (16*(i%4)).toUInt64
  if i < 4 then {f with a := f.a ||| z}
  else if i < 8 then {f with b := f.b ||| z}
  else if i < 12 then {f with c := f.c ||| z}
  else {f with d := f.d ||| z}
def singleton (i : Nat) : Flux :=
  addRow' zero (i/16) ((1 : UInt16) <<< (i%16).toUInt16)

def pop16 (x : UInt16) : UInt16 :=
  let x : UInt16 := x - ((x >>> 1) &&& (0x5555 : UInt16))
  let x : UInt16 := (x &&& (0x3333 : UInt16)) + ((x >>> 2) &&& (0x3333 : UInt16))
  let x : UInt16 := (x + (x >>> 4)) &&& (0x0f0f : UInt16)
  (x + (x >>> 8)) &&& (0x1f : UInt16)

def left (i : Nat) : Nat := (i%16)*16+i/16
def right (i : Nat) : Nat := ((i/16) ^^^ (i%16))*16+i%16
def tau (i : Nat) : Nat := (i/16)*16+((i/16) ^^^ (i%16))

def mapBits (f : Flux) (g : Nat → Nat) : Flux := Id.run do
  let mut out := zero
  for p in [:16] do
    let mut word := (row f p).toNat
    while word != 0 do
      let edited := word &&& (word-1)
      let v := (word-edited).log2
      out := orFlux out (singleton (g (16*p+v)))
      word := edited
  return out

def xorTable : Array (Array UInt16) := Id.run do
  let mut z := #[]
  for d in [:16] do
    let mut xs := Array.emptyWithCapacity 65536
    xs := xs.push 0
    for i in [1:65536] do
      let j := i &&& (i-1)
      let v := ((i-j).log2) ^^^ d
      xs := xs.push (xs[j]! ||| ((1 : UInt16) <<< v.toUInt16))
    z := z.push xs
  return z

def xorRow (x : UInt16) (d : Nat) : UInt16 := (xorTable[d]!)[x.toNat]!

def stabilize (f : Flux) (low high : Nat) : Bool :=
  (Array.range 16).all fun j => xorRow (row f j) low == row f (j ^^^ high)

def pairInvariant (f : Flux) : Bool :=
  (Array.range 15).any fun j =>
    let d := j+1
    pop16 d.toUInt16 <= 2 && stabilize f d 0 && stabilize f 0 d

structure Prepar where
  raw : Row
  r : Flux
  size : Nat
deriving Inhabited

def ready (x : Row) : Prepar :=
  let n := (Array.range 16).foldl (fun t j => t + (pop16 (row x.f j)).toNat) 0
  ⟨x,mapBits x.f right,n⟩

def xorL (x y : Flux) : Flux := Id.run do
  let a := (Array.range 16).map (row x)
  let b := (Array.range 16).map (row y)
  let na := a.map pop16
  let nb := b.map pop16
  let mut out := zero
  for k in [:16] do
    let mut f : UInt16 := 0
    for ai in [:16] do
      if f == 65535 then break
      let bi := ai ^^^ k
      let u := a[ai]!
      let v := b[bi]!
      if u != 0 && v != 0 then
        let x := na[ai]!
        let y := nb[bi]!
        if x+y>16 then
          f := 65535
          break
        let (l,r) := if x <= y then (u,v) else (v,u)
        let mut ll := l.toNat
        while ll != 0 && f != 65535 do
          let edited := ll &&& (ll-1)
          f := f ||| xorRow r (ll-edited).log2
          ll := edited
    out := addRow' out k f
  return out

def forkExact (xLeft yRight : Flux) : Flux :=
  let z := xorL xLeft yRight
  if z == full then z else
    let other := (Array.range 16).foldl (fun q i => addRow' q i (xorRow (row z i) i)) zero
    orFlux z other

def productBound (a b c : UInt8) : Bool :=
  let C := cuts[c.toNat]?.getD []
  (cuts[a.toNat]?.getD []).all fun (x,y) =>
    (cuts[b.toNat]?.getD []).all fun (u,v) =>
      let i := min 4 (min (x+u) (1+y+v))
      let j := min 4 (min (1+x+u) (y+v))
      C.any fun (k,l) => i ≤ k && j ≤ l

def productTable := Array.ofFn (n := 5832) fun j =>
  productBound (j.val / 324).toUInt8 ((j.val / 18)%18).toUInt8 (j.val%18).toUInt8

def bounds (a b c : Sig) : Bool :=
  (Array.range 16).all fun j =>
     productTable[(a.get j).toNat*324 + (b.get j).toNat*18 + (c.get j).toNat]!

def leafSig (mark : Nat) : Sig :=
  pack ((Array.range 16).map fun j => if j.testBit mark then 3 else 2)

abbrev Dict := Std.HashMap Flux Sig

def orbit (moves : Array Move) (r : Row) : Array Row :=
  let a := moves.foldl (init := ({} : Dict)) fun m t => m.insert (t.flux r.f) (permSig t.pm r.s)
  a.toArray.map fun (f,s) => ⟨f,s⟩

def closureShard (lines : Array String) (lower upper : Nat) : IO Bool := do
  let some rows := readRows lines | return false
  let moves := perms.map mkMove
  let mut dict : Dict := {}
  let mut thinOrbits : Array (Array Prepar) := #[]
  let base := rows.extract 0 3796
  for i in [:rows.size] do
    let r := rows[i]!
    if r.f == zero || r.f == full || (r.f.rich != (i ≥ 3796)) then return false
    -- Check the cut certificate agrees under all possible label transports.
    let mut canonOrbit : Dict := {}
    for m in moves do
      let f := m.flux r.f
      let s := permSig m.pm r.s
      if let some d := dict[f]? then
        if s != d then return false
      dict := dict.insert f s
      if i < 3796 then canonOrbit := canonOrbit.insert f s
    if (i+1)%10000 == 0 then IO.println s!"prepared rows {i+1}, orbit map {dict.size}"
    if i < 3796 then
      thinOrbits := thinOrbits.push (canonOrbit.toArray.map fun (f,s) => ready ⟨f,s⟩)
  for i in [:5] do
    let f := singleton (if i==4 then 0 else 1 <<< i)
    if dict[f]? != some (leafSig i) then return false
  IO.println s!"all transports ready: {dict.size} labeled rows; {thinOrbits.size} base profiles"
  for i in [lower:min upper 3796] do
    let a := ready base[i]!
    let l := mapBits a.raw.f left
    for j in [:i+1] do
      for b in thinOrbits[j]! do
        if a.size+b.size<=256 then
          let z := forkExact l b.r
          if z != full && !pairInvariant z then
            let some c := dict[z]? | return false
            if !bounds a.raw.s b.raw.s c then return false
    if (i+1)%100==0 then IO.println s!"checked through left index {i}"
  return true

end TripodClosure
