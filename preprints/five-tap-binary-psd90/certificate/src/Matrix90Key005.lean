import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk005 : List (Fin 1291) := [50, 51, 52, 53, 54, 55, 56, 57, 58, 59]
theorem keyChunk005_pass : keyChunk005.all keyCheck=true := by decide
#print axioms keyChunk005_pass
end Stencil90
