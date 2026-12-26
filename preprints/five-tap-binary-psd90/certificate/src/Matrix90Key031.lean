import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk031 : List (Fin 1291) := [310, 311, 312, 313, 314, 315, 316, 317, 318, 319]
theorem keyChunk031_pass : keyChunk031.all keyCheck=true := by decide
#print axioms keyChunk031_pass
end Stencil90
