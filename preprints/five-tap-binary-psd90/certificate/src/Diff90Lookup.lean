import Diff90Part000
import Diff90Part001
import Diff90Part002
import Diff90Part003
import Diff90Part004
import Diff90Part005
import Diff90Part006
import Diff90Part007
import Diff90Part008
import Diff90Part009
import Diff90Part010
import Diff90Part011
import Diff90Part012
import Diff90Part013
import Diff90Part014
import Diff90Part015
import Diff90Part016
import Diff90Part017
import Diff90Part018
import Diff90Part019
import Diff90Part020
import Diff90Part021
import Diff90Part022
import Diff90Part023
import Diff90Part024
import Diff90Part025
import Diff90Part026
import Diff90Part027
import Diff90Part028
import Diff90Part029
import Diff90Part030
import Diff90Part031
import Diff90Part032
import Diff90Part033
import Diff90Part034
import Diff90Part035
import Diff90Part036
import Diff90Part037
import Diff90Part038
import Diff90Part039
import Diff90Part040
import Diff90Part041
import Diff90Part042
import Diff90Part043
import Diff90Part044
import Diff90Part045
import Diff90Part046
import Diff90Part047
import Diff90Part048
import Diff90Part049
import Diff90Part050
import Diff90Part051
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def Diff90Lookup (i : ℕ) : Array (ℤ) :=
 match i / 25 with
 | 0 => Diff90Part000Data.getD (i % 25) (#[])
 | 1 => Diff90Part001Data.getD (i % 25) (#[])
 | 2 => Diff90Part002Data.getD (i % 25) (#[])
 | 3 => Diff90Part003Data.getD (i % 25) (#[])
 | 4 => Diff90Part004Data.getD (i % 25) (#[])
 | 5 => Diff90Part005Data.getD (i % 25) (#[])
 | 6 => Diff90Part006Data.getD (i % 25) (#[])
 | 7 => Diff90Part007Data.getD (i % 25) (#[])
 | 8 => Diff90Part008Data.getD (i % 25) (#[])
 | 9 => Diff90Part009Data.getD (i % 25) (#[])
 | 10 => Diff90Part010Data.getD (i % 25) (#[])
 | 11 => Diff90Part011Data.getD (i % 25) (#[])
 | 12 => Diff90Part012Data.getD (i % 25) (#[])
 | 13 => Diff90Part013Data.getD (i % 25) (#[])
 | 14 => Diff90Part014Data.getD (i % 25) (#[])
 | 15 => Diff90Part015Data.getD (i % 25) (#[])
 | 16 => Diff90Part016Data.getD (i % 25) (#[])
 | 17 => Diff90Part017Data.getD (i % 25) (#[])
 | 18 => Diff90Part018Data.getD (i % 25) (#[])
 | 19 => Diff90Part019Data.getD (i % 25) (#[])
 | 20 => Diff90Part020Data.getD (i % 25) (#[])
 | 21 => Diff90Part021Data.getD (i % 25) (#[])
 | 22 => Diff90Part022Data.getD (i % 25) (#[])
 | 23 => Diff90Part023Data.getD (i % 25) (#[])
 | 24 => Diff90Part024Data.getD (i % 25) (#[])
 | 25 => Diff90Part025Data.getD (i % 25) (#[])
 | 26 => Diff90Part026Data.getD (i % 25) (#[])
 | 27 => Diff90Part027Data.getD (i % 25) (#[])
 | 28 => Diff90Part028Data.getD (i % 25) (#[])
 | 29 => Diff90Part029Data.getD (i % 25) (#[])
 | 30 => Diff90Part030Data.getD (i % 25) (#[])
 | 31 => Diff90Part031Data.getD (i % 25) (#[])
 | 32 => Diff90Part032Data.getD (i % 25) (#[])
 | 33 => Diff90Part033Data.getD (i % 25) (#[])
 | 34 => Diff90Part034Data.getD (i % 25) (#[])
 | 35 => Diff90Part035Data.getD (i % 25) (#[])
 | 36 => Diff90Part036Data.getD (i % 25) (#[])
 | 37 => Diff90Part037Data.getD (i % 25) (#[])
 | 38 => Diff90Part038Data.getD (i % 25) (#[])
 | 39 => Diff90Part039Data.getD (i % 25) (#[])
 | 40 => Diff90Part040Data.getD (i % 25) (#[])
 | 41 => Diff90Part041Data.getD (i % 25) (#[])
 | 42 => Diff90Part042Data.getD (i % 25) (#[])
 | 43 => Diff90Part043Data.getD (i % 25) (#[])
 | 44 => Diff90Part044Data.getD (i % 25) (#[])
 | 45 => Diff90Part045Data.getD (i % 25) (#[])
 | 46 => Diff90Part046Data.getD (i % 25) (#[])
 | 47 => Diff90Part047Data.getD (i % 25) (#[])
 | 48 => Diff90Part048Data.getD (i % 25) (#[])
 | 49 => Diff90Part049Data.getD (i % 25) (#[])
 | 50 => Diff90Part050Data.getD (i % 25) (#[])
 | 51 => Diff90Part051Data.getD (i % 25) (#[])
 | _ => #[]
end Stencil90
