import HasseGridBitLoop
import HasseGridGeometric
import HasseEdgePolynomials

/-! The positive degree-six job in batch 252. Evaluate its block counts
without requiring the large-minor enumeration as an import. -/
namespace HasseCounting.Stack.Minor.Tails.Block252
open Packing Differences
set_option maxRecDepth 8000
set_option maxHeartbeats 32000000

def coefficients : List ℤ :=
  [0, 0, 0, -1606078125, 247898272500000, -96383658412800000, 208971104256000000]

def segment (s B n : ℕ) :=
  ParallelBits.run 213 B 6 n (fun k =>
    difference k (fun a => geometric 213 B 7 (fun i =>
      Pivot.value (((2+s : ℕ) : ℤ) + B*(a : ℤ) + i) coefficients)) 0)

def cut (i : ℕ) := if i < 16 then min (3784704*i) 60555267 else 60555267

def slice (i : ℕ) :=
  let n := cut (i+1) - cut i
  let r := n % 16384
  segment (cut i) r 1 + segment (cut i+r) 16384 (n/16384)

theorem first : slice 0 = 338979995 := by decide +kernel

end HasseCounting.Stack.Minor.Tails.Block252
