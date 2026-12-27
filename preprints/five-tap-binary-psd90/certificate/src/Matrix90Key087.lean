import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk087 : List (Fin 1291) := [870, 871, 872, 873, 874, 875, 876, 877, 878, 879]
theorem keyChunk087_pass : keyChunk087.all keyCheck=true := by decide
#print axioms keyChunk087_pass
end Stencil90
