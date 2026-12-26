import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk021 : List (Fin 1291) := [210, 211, 212, 213, 214, 215, 216, 217, 218, 219]
theorem keyChunk021_pass : keyChunk021.all keyCheck=true := by decide
#print axioms keyChunk021_pass
end Stencil90
