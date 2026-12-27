import Q90Part000
import Q90Part001
import Q90Part002
import Q90Part003
import Q90Part004
import Q90Part005
import Q90Part006
import Q90Part007
import Q90Part008
import Q90Part009
import Q90Part010
import Q90Part011
import Q90Part012
import Q90Part013
import Q90Part014
import Q90Part015
import Q90Part016
import Q90Part017
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def Q90Lookup (i : ℕ) : Array (ℤ) :=
 match i / 5 with
 | 0 => Q90Part000Data.getD (i % 5) (#[])
 | 1 => Q90Part001Data.getD (i % 5) (#[])
 | 2 => Q90Part002Data.getD (i % 5) (#[])
 | 3 => Q90Part003Data.getD (i % 5) (#[])
 | 4 => Q90Part004Data.getD (i % 5) (#[])
 | 5 => Q90Part005Data.getD (i % 5) (#[])
 | 6 => Q90Part006Data.getD (i % 5) (#[])
 | 7 => Q90Part007Data.getD (i % 5) (#[])
 | 8 => Q90Part008Data.getD (i % 5) (#[])
 | 9 => Q90Part009Data.getD (i % 5) (#[])
 | 10 => Q90Part010Data.getD (i % 5) (#[])
 | 11 => Q90Part011Data.getD (i % 5) (#[])
 | 12 => Q90Part012Data.getD (i % 5) (#[])
 | 13 => Q90Part013Data.getD (i % 5) (#[])
 | 14 => Q90Part014Data.getD (i % 5) (#[])
 | 15 => Q90Part015Data.getD (i % 5) (#[])
 | 16 => Q90Part016Data.getD (i % 5) (#[])
 | 17 => Q90Part017Data.getD (i % 5) (#[])
 | _ => #[]
end Stencil90
