import Matrix90Sparse
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
def rowMass (i : Fin 90) : ℤ := (List.ofFn (fun j : Fin 90=>q i j)).sum
end Stencil90
