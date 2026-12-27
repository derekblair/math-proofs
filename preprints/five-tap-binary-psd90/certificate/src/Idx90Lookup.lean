import Idx90Part000
import Idx90Part001
import Idx90Part002
import Idx90Part003
import Idx90Part004
import Idx90Part005
import Idx90Part006
import Idx90Part007
import Idx90Part008
import Idx90Part009
import Idx90Part010
import Idx90Part011
import Idx90Part012
import Idx90Part013
import Idx90Part014
import Idx90Part015
import Idx90Part016
import Idx90Part017
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def Idx90Lookup (i : ℕ) : Array (Fin 1291) :=
 match i / 5 with
 | 0 => Idx90Part000Data.getD (i % 5) (#[])
 | 1 => Idx90Part001Data.getD (i % 5) (#[])
 | 2 => Idx90Part002Data.getD (i % 5) (#[])
 | 3 => Idx90Part003Data.getD (i % 5) (#[])
 | 4 => Idx90Part004Data.getD (i % 5) (#[])
 | 5 => Idx90Part005Data.getD (i % 5) (#[])
 | 6 => Idx90Part006Data.getD (i % 5) (#[])
 | 7 => Idx90Part007Data.getD (i % 5) (#[])
 | 8 => Idx90Part008Data.getD (i % 5) (#[])
 | 9 => Idx90Part009Data.getD (i % 5) (#[])
 | 10 => Idx90Part010Data.getD (i % 5) (#[])
 | 11 => Idx90Part011Data.getD (i % 5) (#[])
 | 12 => Idx90Part012Data.getD (i % 5) (#[])
 | 13 => Idx90Part013Data.getD (i % 5) (#[])
 | 14 => Idx90Part014Data.getD (i % 5) (#[])
 | 15 => Idx90Part015Data.getD (i % 5) (#[])
 | 16 => Idx90Part016Data.getD (i % 5) (#[])
 | 17 => Idx90Part017Data.getD (i % 5) (#[])
 | _ => #[]
end Stencil90
