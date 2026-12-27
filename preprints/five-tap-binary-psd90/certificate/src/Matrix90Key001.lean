import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk001 : List (Fin 1291) := [10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
theorem keyChunk001_pass : keyChunk001.all keyCheck=true := by decide
#print axioms keyChunk001_pass
end Stencil90
