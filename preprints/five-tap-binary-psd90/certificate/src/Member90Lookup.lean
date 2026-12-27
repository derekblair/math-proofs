import Member90Part000
import Member90Part001
import Member90Part002
import Member90Part003
import Member90Part004
import Member90Part005
import Member90Part006
import Member90Part007
import Member90Part008
import Member90Part009
import Member90Part010
import Member90Part011
import Member90Part012
import Member90Part013
import Member90Part014
import Member90Part015
import Member90Part016
import Member90Part017
import Member90Part018
import Member90Part019
import Member90Part020
import Member90Part021
import Member90Part022
import Member90Part023
import Member90Part024
import Member90Part025
import Member90Part026
import Member90Part027
import Member90Part028
import Member90Part029
import Member90Part030
import Member90Part031
import Member90Part032
import Member90Part033
import Member90Part034
import Member90Part035
import Member90Part036
import Member90Part037
import Member90Part038
import Member90Part039
import Member90Part040
import Member90Part041
import Member90Part042
import Member90Part043
import Member90Part044
import Member90Part045
import Member90Part046
import Member90Part047
import Member90Part048
import Member90Part049
import Member90Part050
import Member90Part051
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def Member90Lookup (i : ℕ) : List (Fin 90×Fin 90) :=
 match i / 25 with
 | 0 => Member90Part000Data.getD (i % 25) ([])
 | 1 => Member90Part001Data.getD (i % 25) ([])
 | 2 => Member90Part002Data.getD (i % 25) ([])
 | 3 => Member90Part003Data.getD (i % 25) ([])
 | 4 => Member90Part004Data.getD (i % 25) ([])
 | 5 => Member90Part005Data.getD (i % 25) ([])
 | 6 => Member90Part006Data.getD (i % 25) ([])
 | 7 => Member90Part007Data.getD (i % 25) ([])
 | 8 => Member90Part008Data.getD (i % 25) ([])
 | 9 => Member90Part009Data.getD (i % 25) ([])
 | 10 => Member90Part010Data.getD (i % 25) ([])
 | 11 => Member90Part011Data.getD (i % 25) ([])
 | 12 => Member90Part012Data.getD (i % 25) ([])
 | 13 => Member90Part013Data.getD (i % 25) ([])
 | 14 => Member90Part014Data.getD (i % 25) ([])
 | 15 => Member90Part015Data.getD (i % 25) ([])
 | 16 => Member90Part016Data.getD (i % 25) ([])
 | 17 => Member90Part017Data.getD (i % 25) ([])
 | 18 => Member90Part018Data.getD (i % 25) ([])
 | 19 => Member90Part019Data.getD (i % 25) ([])
 | 20 => Member90Part020Data.getD (i % 25) ([])
 | 21 => Member90Part021Data.getD (i % 25) ([])
 | 22 => Member90Part022Data.getD (i % 25) ([])
 | 23 => Member90Part023Data.getD (i % 25) ([])
 | 24 => Member90Part024Data.getD (i % 25) ([])
 | 25 => Member90Part025Data.getD (i % 25) ([])
 | 26 => Member90Part026Data.getD (i % 25) ([])
 | 27 => Member90Part027Data.getD (i % 25) ([])
 | 28 => Member90Part028Data.getD (i % 25) ([])
 | 29 => Member90Part029Data.getD (i % 25) ([])
 | 30 => Member90Part030Data.getD (i % 25) ([])
 | 31 => Member90Part031Data.getD (i % 25) ([])
 | 32 => Member90Part032Data.getD (i % 25) ([])
 | 33 => Member90Part033Data.getD (i % 25) ([])
 | 34 => Member90Part034Data.getD (i % 25) ([])
 | 35 => Member90Part035Data.getD (i % 25) ([])
 | 36 => Member90Part036Data.getD (i % 25) ([])
 | 37 => Member90Part037Data.getD (i % 25) ([])
 | 38 => Member90Part038Data.getD (i % 25) ([])
 | 39 => Member90Part039Data.getD (i % 25) ([])
 | 40 => Member90Part040Data.getD (i % 25) ([])
 | 41 => Member90Part041Data.getD (i % 25) ([])
 | 42 => Member90Part042Data.getD (i % 25) ([])
 | 43 => Member90Part043Data.getD (i % 25) ([])
 | 44 => Member90Part044Data.getD (i % 25) ([])
 | 45 => Member90Part045Data.getD (i % 25) ([])
 | 46 => Member90Part046Data.getD (i % 25) ([])
 | 47 => Member90Part047Data.getD (i % 25) ([])
 | 48 => Member90Part048Data.getD (i % 25) ([])
 | 49 => Member90Part049Data.getD (i % 25) ([])
 | 50 => Member90Part050Data.getD (i % 25) ([])
 | 51 => Member90Part051Data.getD (i % 25) ([])
 | _ => []
end Stencil90
