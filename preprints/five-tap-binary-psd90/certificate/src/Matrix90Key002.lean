import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk002 : List (Fin 1291) := [20, 21, 22, 23, 24, 25, 26, 27, 28, 29]
theorem keyChunk002_pass : keyChunk002.all keyCheck=true := by decide
#print axioms keyChunk002_pass
end Stencil90
