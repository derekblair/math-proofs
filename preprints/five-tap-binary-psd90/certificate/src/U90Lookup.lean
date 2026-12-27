import U90Part000
import U90Part001
import U90Part002
import U90Part003
import U90Part004
import U90Part005
import U90Part006
import U90Part007
import U90Part008
import U90Part009
import U90Part010
import U90Part011
import U90Part012
import U90Part013
import U90Part014
import U90Part015
import U90Part016
import U90Part017
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def U90Lookup (i : ℕ) : Array (ℤ) :=
 match i / 5 with
 | 0 => U90Part000Data.getD (i % 5) (#[])
 | 1 => U90Part001Data.getD (i % 5) (#[])
 | 2 => U90Part002Data.getD (i % 5) (#[])
 | 3 => U90Part003Data.getD (i % 5) (#[])
 | 4 => U90Part004Data.getD (i % 5) (#[])
 | 5 => U90Part005Data.getD (i % 5) (#[])
 | 6 => U90Part006Data.getD (i % 5) (#[])
 | 7 => U90Part007Data.getD (i % 5) (#[])
 | 8 => U90Part008Data.getD (i % 5) (#[])
 | 9 => U90Part009Data.getD (i % 5) (#[])
 | 10 => U90Part010Data.getD (i % 5) (#[])
 | 11 => U90Part011Data.getD (i % 5) (#[])
 | 12 => U90Part012Data.getD (i % 5) (#[])
 | 13 => U90Part013Data.getD (i % 5) (#[])
 | 14 => U90Part014Data.getD (i % 5) (#[])
 | 15 => U90Part015Data.getD (i % 5) (#[])
 | 16 => U90Part016Data.getD (i % 5) (#[])
 | 17 => U90Part017Data.getD (i % 5) (#[])
 | _ => #[]
end Stencil90
