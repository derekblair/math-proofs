import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk004 : List (Fin 1291) := [40, 41, 42, 43, 44, 45, 46, 47, 48, 49]
theorem keyChunk004_pass : keyChunk004.all keyCheck=true := by decide
#print axioms keyChunk004_pass
end Stencil90
