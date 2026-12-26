import W90Part000
import W90Part001
import W90Part002
import W90Part003
import W90Part004
import W90Part005
import W90Part006
import W90Part007
import W90Part008
import W90Part009
import W90Part010
import W90Part011
import W90Part012
import W90Part013
import W90Part014
import W90Part015
import W90Part016
import W90Part017
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def W90Lookup (i : ℕ) : Array (ℤ) :=
 match i / 5 with
 | 0 => W90Part000Data.getD (i % 5) (#[])
 | 1 => W90Part001Data.getD (i % 5) (#[])
 | 2 => W90Part002Data.getD (i % 5) (#[])
 | 3 => W90Part003Data.getD (i % 5) (#[])
 | 4 => W90Part004Data.getD (i % 5) (#[])
 | 5 => W90Part005Data.getD (i % 5) (#[])
 | 6 => W90Part006Data.getD (i % 5) (#[])
 | 7 => W90Part007Data.getD (i % 5) (#[])
 | 8 => W90Part008Data.getD (i % 5) (#[])
 | 9 => W90Part009Data.getD (i % 5) (#[])
 | 10 => W90Part010Data.getD (i % 5) (#[])
 | 11 => W90Part011Data.getD (i % 5) (#[])
 | 12 => W90Part012Data.getD (i % 5) (#[])
 | 13 => W90Part013Data.getD (i % 5) (#[])
 | 14 => W90Part014Data.getD (i % 5) (#[])
 | 15 => W90Part015Data.getD (i % 5) (#[])
 | 16 => W90Part016Data.getD (i % 5) (#[])
 | 17 => W90Part017Data.getD (i % 5) (#[])
 | _ => #[]
end Stencil90
