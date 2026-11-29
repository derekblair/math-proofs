import ClosureCompute

namespace TripodClosure
def run (xs : List String) : IO UInt32 := do
  let [file,start,stop] := xs | return 2
  let some a := start.toNat? | return 2
  let some b := stop.toNat? | return 2
  let lines := (← IO.FS.readFile file).splitOn "\n"
  let lines := lines.filter (!·.isEmpty) |>.toArray
  let result ← closureShard lines a b
  IO.println s!"Lean closure indices [{a},{b}): {result}"
  return if result then 0 else 1
end TripodClosure
def main : List String → IO UInt32 := TripodClosure.run
