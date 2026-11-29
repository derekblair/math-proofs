import FastProofShard

def main (args : List String) : IO UInt32 := do
  let [mode,file,start,stop] := args | return 2
  let some lo := start.toNat? | return 2
  let some hi := stop.toNat? | return 2
  let lines := ((← IO.FS.readFile file).splitOn "\n").filter (!·.isEmpty) |>.toArray
  let result := if mode = "proof" then TripodClosurePure.fastProofShard lines lo hi
    else TripodClosurePure.closureShard lines lo hi
  IO.println s!"Closure indices [{lo},{hi}): {result}"
  return if result then 0 else 1
