import Witness90Part000
import Witness90Part001
import Witness90Part002
import Witness90Part003
import Witness90Part004
import Witness90Part005
import Witness90Part006
import Witness90Part007
import Witness90Part008
import Witness90Part009
import Witness90Part010
import Witness90Part011
import Witness90Part012
import Witness90Part013
import Witness90Part014
import Witness90Part015
import Witness90Part016
import Witness90Part017
import Witness90Part018
import Witness90Part019
import Witness90Part020
import Witness90Part021
import Witness90Part022
import Witness90Part023
import Witness90Part024
import Witness90Part025
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def Witness90Lookup (i : ℕ) : Option ((Fin 5×Fin 5)×(Fin 5×Fin 5)) :=
 match i / 50 with
 | 0 => Witness90Part000Data.getD (i % 50) (none)
 | 1 => Witness90Part001Data.getD (i % 50) (none)
 | 2 => Witness90Part002Data.getD (i % 50) (none)
 | 3 => Witness90Part003Data.getD (i % 50) (none)
 | 4 => Witness90Part004Data.getD (i % 50) (none)
 | 5 => Witness90Part005Data.getD (i % 50) (none)
 | 6 => Witness90Part006Data.getD (i % 50) (none)
 | 7 => Witness90Part007Data.getD (i % 50) (none)
 | 8 => Witness90Part008Data.getD (i % 50) (none)
 | 9 => Witness90Part009Data.getD (i % 50) (none)
 | 10 => Witness90Part010Data.getD (i % 50) (none)
 | 11 => Witness90Part011Data.getD (i % 50) (none)
 | 12 => Witness90Part012Data.getD (i % 50) (none)
 | 13 => Witness90Part013Data.getD (i % 50) (none)
 | 14 => Witness90Part014Data.getD (i % 50) (none)
 | 15 => Witness90Part015Data.getD (i % 50) (none)
 | 16 => Witness90Part016Data.getD (i % 50) (none)
 | 17 => Witness90Part017Data.getD (i % 50) (none)
 | 18 => Witness90Part018Data.getD (i % 50) (none)
 | 19 => Witness90Part019Data.getD (i % 50) (none)
 | 20 => Witness90Part020Data.getD (i % 50) (none)
 | 21 => Witness90Part021Data.getD (i % 50) (none)
 | 22 => Witness90Part022Data.getD (i % 50) (none)
 | 23 => Witness90Part023Data.getD (i % 50) (none)
 | 24 => Witness90Part024Data.getD (i % 50) (none)
 | 25 => Witness90Part025Data.getD (i % 50) (none)
 | _ => none
end Stencil90
