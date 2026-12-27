import Matrix90Core
import Idx90Lookup
import Diff90Lookup
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def diff (d : Fin 1291) (v : Fin 5) : ℤ := (Diff90Lookup d.val).getD v.val 0
def g (p : Fin 90×Fin 90) : Fin 1291 := (Idx90Lookup p.1.val).getD p.2.val 0
def z : Fin 1291 := 645
end Stencil90
