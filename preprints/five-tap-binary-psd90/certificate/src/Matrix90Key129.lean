import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk129 : List (Fin 1291) := [1290]
theorem keyChunk129_pass : keyChunk129.all keyCheck=true := by decide
#print axioms keyChunk129_pass
end Stencil90
