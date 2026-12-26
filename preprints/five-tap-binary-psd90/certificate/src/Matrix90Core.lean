import GramResidualInt
import FourBlockCollision
import W90Lookup
import Q90Lookup
import U90Lookup
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Finset StencilPSD
def W (i : Fin 90) (v : Fin 5) : ℤ := (W90Lookup i.val).getD v.val 0
def q : Matrix (Fin 90) (Fin 90) ℤ := fun i j=>(Q90Lookup i.val).getD j.val 0
def U (i j : Fin 90) : ℤ := (U90Lookup i.val).getD j.val 0
def scale : ℤ := 1000000000
def delta : ℤ := 7699650394
def c : ℤ := 5412876
def Q : Matrix (Fin 90) (Fin 90) ℝ := fun i j=>(q i j:ℝ)
end Stencil90
