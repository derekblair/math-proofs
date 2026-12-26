import Matrix90DiffData
import Member90Lookup
import Witness90Lookup
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def members (d : Fin 1291) : List (Fin 90×Fin 90) := Member90Lookup d.val
def witness (d : Fin 1291) : Option ((Fin 5×Fin 5)×(Fin 5×Fin 5)) := Witness90Lookup d.val
def fibreFast (d : Fin 1291) : ℤ := ((members d).map (fun p=>q p.1 p.2)).sum
end Stencil90
