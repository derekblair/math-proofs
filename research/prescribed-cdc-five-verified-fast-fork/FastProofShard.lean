import FastWordCompute
namespace TripodClosurePure
open TripodTerminal

def fastProofShard (lines : Array String) (lower upper : Nat) : Bool := Id.run do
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
    if i < 3796 then
      thinOrbits := thinOrbits.push (canonOrbit.toArray.map fun (f,s) => ready ⟨f,s⟩)
  for i in [:5] do
    let f := singleton (if i==4 then 0 else 1 <<< i)
    if dict[f]? != some (leafSig i) then return false
  for i in [lower:min upper 3796] do
    let a := ready base[i]!
    let l := mapBits a.raw.f left
    for j in [:i+1] do
      for b in thinOrbits[j]! do
        if a.size+b.size<=256 then
          let z := fastFork l b.r
          if z != full && !pairInvariant z then
            let some c := dict[z]? | return false
            if !bounds a.raw.s b.raw.s c then return false
  return true

end TripodClosurePure
