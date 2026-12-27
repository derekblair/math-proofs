import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk012 : List (Fin 1291) := [120, 121, 122, 123, 124, 125, 126, 127, 128, 129]
theorem keyChunk012_pass : keyChunk012.all keyCheck=true := by decide
#print axioms keyChunk012_pass
end Stencil90
